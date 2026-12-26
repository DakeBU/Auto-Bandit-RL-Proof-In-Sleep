import BanditRLProof.RL.AscentDenominator

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, p. 121.
Supporting Theorem 10.3. A centered gain cannot stay uniformly positive at one action under exact updates with a positive coefficient floor.
-/

open Filter Topology Finset
open BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem no_persistent_gain {A : Type*} [Fintype A] [Nonempty A]
    (z b : ℕ → A → ℝ) (c : ℕ → ℝ) (l u M : ℝ) (hl : 0 < l) (hM : 0 ≤ M)
    (hc : ∀ t, c t ∈ Set.Icc l u) (hb : ∀ t a, |b t a| ≤ M)
    (hcenter : ∀ t, ∑ a, softmaxProbability (z t) a * b t a = 0)
    (hstep : ∀ t, z (t+1) = ascentRow (z t) (b t) (c t))
    (i : A) (δ : ℝ) (hδ : 0 < δ) (N : ℕ) :
    ∃ t ≥ N, b t i < δ := by
  by_contra! bad
  let D := fun t => softmaxDenominator (z t)
  let f := fun t => Real.exp (-z t i)
  let p := Real.exp (-(u*M)) * (l*δ)
  let q := Real.exp (u*M) * (u*M)
  have hu := hl.trans_le ((hc N).1.trans (hc N).2)
  have hp : 0 < p := by unfold p; positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have hf (t : ℕ) : 0 < f t := Real.exp_pos _
  have drop (t : ℕ) (ht : t ≥ N) : p / D t ≤ f t - f (t+1) := by
    dsimp [f]
    rw [hstep t]
    exact row_reciprocal_drop _ _ _ l u M δ hl hδ (hc t) hM (hb t) i (bad t ht)
  have small (a : A) : ∃ R : ℝ, ∀ t ≥ N, Real.exp (-z t a) ≤ R := by
    refine ⟨_,row_barrier_bound f (fun t => Real.exp (-z t a)) D N p q hp hq
      (fun t _ => (hf t).le) drop ?_⟩
    intro t _
    dsimp only
    rw [hstep t]
    exact row_reciprocal_growth _ _ _ u M ⟨hl.le.trans (hc t).1,(hc t).2⟩ hM (hb t) a
  have same (t : ℕ) (ht : t ≥ N) : ∑ a, z t a = ∑ a, z N a := by
    induction t,ht using Nat.le_induction with
    | base => rfl
    | succ n _ ih =>
      rw [hstep n, ascent_row_mass _ _ _ (hcenter n), ih]
  obtain ⟨B,hB,hden⟩ := bounded_row_denominators z N same small
  have dec (t : ℕ) (ht : t ≥ N) : p / B ≤ f t - f (t+1) :=
    (div_le_div_of_nonneg_left hp.le (softmaxDenominator_pos _) (hden t ht)).trans (drop t ht)
  have many (k : ℕ) : f (N+k) + k * (p / B) ≤ f N := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← Nat.add_assoc]
      linarith [dec (N+k) (Nat.le_add_right N k)]
  obtain ⟨k,hk⟩ := exists_nat_gt (f N / (p / B))
  have hh := (div_lt_iff₀ (div_pos hp hB)).mp hk
  linarith only [many k, hh, hf (N+k)]

theorem row_limit_nonpos {A : Type*} [Fintype A] [Nonempty A]
    (z b : ℕ → A → ℝ) (c : ℕ → ℝ) (l u M : ℝ) (hl : 0 < l) (hM : 0 ≤ M)
    (hc : ∀ t, c t ∈ Set.Icc l u) (hb : ∀ t a, |b t a| ≤ M)
    (hcenter : ∀ t, ∑ a, softmaxProbability (z t) a * b t a = 0)
    (hstep : ∀ t, z (t+1) = ascentRow (z t) (b t) (c t))
    (i : A) (v : ℝ) (hv : Tendsto (fun t => b t i) atTop (𝓝 v)) :
    v ≤ 0 := by
  by_contra! hv'
  have he : ∀ᶠ t in atTop, v / 2 < b t i := hv.eventually (Ioi_mem_nhds (half_lt_self hv'))
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  obtain ⟨t,ht,hsmall⟩ := no_persistent_gain z b c l u M hl hM hc hb hcenter hstep i
    (v/2) (half_pos hv') N
  exact (hN t ht).not_ge hsmall.le

end BanditRLProof.PolicyGradient

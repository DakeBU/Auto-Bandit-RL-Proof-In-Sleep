import BanditRLProof.OnlineScaledMinimum

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, pp. 86–87, with the base domain on pp. 63–64.
Derive regret in terms of the comparator’s coordinate scales.
-/

open Finset BanditRL.OnlineGamma BanditRL.OnlineBregman

noncomputable section

namespace BanditRL.OnlineEntropy

def scalePlay {d : ℕ} (η : ℝ) (c : Fin d → ℝ) (g x : ℕ → Fin d → ℝ) (T : ℕ) : Prop :=
  0 < η ∧ (∀ i, 0 < c i) ∧ x 0 ∈ nonnegativeMassSimplex d 1 ∧ (∀ i, 0 < x 0 i) ∧
  ∀ t < T, (∀ i, |g t i| ≤ c i) ∧ scaleStep η c (g t) (x t) (x (t+1))

theorem scale_run_exists {d : ℕ} {η : ℝ} {c b : Fin d → ℝ} (g : ℕ → Fin d → ℝ)
    (T : ℕ) (hη : 0 < η) (hc : ∀ i, 0 < c i)
    (hbs : b ∈ nonnegativeMassSimplex d 1) (hb : ∀ i, 0 < b i)
    (hg : ∀ t < T, ∀ i, |g t i| ≤ c i) :
    ∃ x, x 0 = b ∧ scalePlay η c g x T := by
  let V := {z : Fin d → ℝ // z ∈ nonnegativeMassSimplex d 1 ∧ ∀ i, 0 < z i}
  have step (t : ℕ) (z : V) : ∃ v : V, scaleStep η c (g t) z.1 v.1 := by
    obtain ⟨y,hy,_⟩ := scale_step_unique η c (g t) z.1 hc z.2.1 z.2.2
    have he := (scale_step_exact η c (g t) z.1 y hc z.2.1 z.2.2).mp hy
    exact ⟨⟨y,he.1,he.2.1⟩,hy⟩
  choose next hnext using step
  let z : ℕ → V := Nat.rec (motive := fun _ => V) ⟨b,hbs,hb⟩ next
  exact ⟨fun t => (z t).1,rfl,hη,hc,hbs,hb,fun t ht => ⟨hg t ht,hnext t (z t)⟩⟩

theorem scale_round {d : ℕ} {η : ℝ} {c g x y : Fin d → ℝ}
    (hη : 0 < η) (hb : η ≤ 1/5) (hc : ∀ i, 0 < c i)
    (hxs : x ∈ nonnegativeMassSimplex d 1) (hx : ∀ i, 0 < x i)
    (hg : ∀ i, |g i| ≤ c i) (step : scaleStep η c g x y)
    (u : Fin d → ℝ) (hu : u ∈ nonnegativeMassSimplex d 1) :
    (∀ i, 0 < y i) ∧
    η * (∑ i, g i * (x i - u i)) ≤
      divergence (weightedEntropy c) u x - divergence (weightedEntropy c) u y +
      η ^ 2 * (∑ i, u i * g i ^ 2 / c i) := by
  obtain ⟨hys,hy,r,hr⟩ := (scale_step_exact η c g x y hc hxs hx).mp step
  refine ⟨hy,?_⟩
  have he := scale_compare hx hy hys hr u hu
  have hm : η * (∑ i, g i * x i) - η * (∑ i, scaledFee η (c i) (g i) * y i) ≤
      divergence (weightedEntropy c) y x := by
    rw [(scale_formula c y x hys.1 hx).2,mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    rw [← mul_assoc,← mul_assoc η]
    exact scale_move_charge hη hb (hc i) (hg i) (hx i) (hy i)
  have hf : η * (∑ i, scaledFee η (c i) (g i) * u i) =
      η * (∑ i, g i * u i) + η^2 * (∑ i, u i * g i^2 / c i) := by
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold scaledFee
    ring
  rw [hf] at he
  simp only [mul_sub,sum_sub_distrib]
  linarith only [hm,he]

theorem scale_play_regret {d T : ℕ} {η : ℝ} {c : Fin d → ℝ}
    {g x : ℕ → Fin d → ℝ} (run : scalePlay η c g x T) (hb : η ≤ 1/5)
    (u : Fin d → ℝ) (hu : u ∈ nonnegativeMassSimplex d 1) :
    (∑ t ∈ range T, ∑ i, g t i * (x t i - u i)) ≤
      divergence (weightedEntropy c) u (x 0) / η +
      η * (∑ t ∈ range T, ∑ i, u i * g t i ^ 2 / c i) := by
  obtain ⟨hη,hc,hxs,hx,hstep⟩ := run
  have partial_sum (n : ℕ) (hn : n ≤ T) :
      x n ∈ nonnegativeMassSimplex d 1 ∧ (∀ i, 0 < x n i) ∧
      η * (∑ t ∈ range n, ∑ i, g t i * (x t i - u i)) ≤
        divergence (weightedEntropy c) u (x 0) - divergence (weightedEntropy c) u (x n) +
        η ^ 2 * (∑ t ∈ range n, ∑ i, u i * g t i ^ 2 / c i) := by
    induction n with
    | zero => exact ⟨hxs,hx,by simp⟩
    | succ n ih =>
      obtain ⟨hs,hp,hi⟩ := ih (by omega)
      obtain ⟨hg,step⟩ := hstep n hn
      obtain ⟨hy,he⟩ := scale_round hη hb hc hs hp hg step u hu
      refine ⟨step.1,hy,?_⟩
      rw [sum_range_succ,sum_range_succ]
      linarith only [hi,he]
  obtain ⟨_,hp,ht⟩ := partial_sum T le_rfl
  have hn := (scale_strict hc hu.1 hp).1
  apply (mul_le_mul_iff_right₀ hη).mp
  rw [mul_add,mul_div_cancel₀ _ hη.ne']
  linarith only [hn,ht]

end BanditRL.OnlineEntropy

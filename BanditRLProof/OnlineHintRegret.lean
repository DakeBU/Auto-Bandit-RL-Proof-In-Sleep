import BanditRLProof.OnlineHintRound

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, pp. 91–94.
Sum the signed correction and retain both bounds.
-/

open BanditRL.OnlineBregman BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader
open Finset

noncomputable section

namespace BanditRL.OnlineConvex

theorem hinted_regret {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p ψ : E → ℝ} {X V : Set E} {μ : ℝ} (m : mirrorModel p ψ X V μ)
    {x₀ : E} (h₀ : x₀ ∈ V ∩ interior X)
    {η : ℕ → ℝ} {g b x : ℕ → E} {T : ℕ}
    (h : hintedPath ψ V x₀ η g b x T)
    (hT : 0 < T) (hη : ∀ t < T, 0 < η t)
    (ℓ : ℕ → E → ℝ) (hg : ∀ t < T,
      g t ∈ SourceSubdifferential (restrictedPenalty V (ℓ t)) (x t))
    {u : E} (hu : u ∈ V) :
    let R := ∑ t ∈ range T, (ℓ t (x t) - ℓ t u)
    let M := (range T).sup' (nonempty_range_iff.mpr (Nat.ne_of_gt hT)) (fun t => divergence ψ u (x t))
    let Q := fun (a : ℝ) (t : ℕ) =>
      inner ℝ (g t - b t) (x t - x (t+1)) - 1/a * divergence ψ (x (t+1)) (x t)
    ((∀ t, t + 1 < T → η (t+1) ≤ η t) →
      R ≤ M / η (T-1) + ∑ t ∈ range T, Q (η t) t) ∧
    (∀ k : ℝ, 0 < k → (∀ t < T, η t = k) →
      R ≤ divergence ψ u x₀ / k + ∑ t ∈ range T, Q k t) ∧
    ∀ t < T,
      let B := dualSize p (g t - b t)
      let C := dualSize p (g t - b t + b (t+1))
      Q (η t) t ≤ η t * (B^2 - max (B-C) 0 ^ 2) / (2*μ) ∧
      η t * (B^2 - max (B-C) 0 ^ 2) / (2*μ) ≤ η t * B * min B (2*C) / (2*μ) := by
  intro R M Q
  let a := fun t => divergence ψ u (x t)
  let f := fun t => inner ℝ (b t) (x t - u)
  let c := fun t => ℓ t (x t) - ℓ t u + (f (t+1) - f t)
  have hsum : ∑ t ∈ range T, c t = R := by
    unfold c
    rw [sum_add_distrib, Finset.sum_range_sub]
    simp only [f, h.2.1, h.2.2.1, inner_zero_left, sub_zero, add_zero]
    rfl
  have hi := hinted_path_interior m h₀ h
  have diff (t : ℕ) (ht : t ≤ T) : DifferentiableAt ℝ ψ (x t) :=
    m.1.2.1.differentiableAt (isOpen_interior.mem_nhds (hi t ht).2)
  have hend : 0 ≤ a T := divergence_nonneg X ψ m.1.1.convexOn u (x T)
    (m.1.2.2.2.2.2.1 hu) (interior_subset (hi T le_rfl).2) (diff T le_rfl)
  have step (t : ℕ) (ht : t < T) :
      c t ≤ (a t - a (t+1)) * (η t)⁻¹ + Q (η t) t :=
    hinted_round m.1.2.2.2.2.1 (hi t ht.le).1 (hi (t+1) ht).1
      (diff t ht.le) (diff (t+1) ht) (hη t ht) (hg t ht) (h.2.2.2 t ht).2 hu
  refine ⟨?_, ?_, fun t ht => hinted_charge m h₀ h ht (hη t ht)⟩
  · intro mono
    rw [← hsum, div_eq_mul_inv M]
    exact mirror_weighted_sum a (fun t => (η t)⁻¹) c (fun t => Q (η t) t) M T hT
      (fun t ht => (inv_pos.mpr (hη t ht)).le)
      (fun t ht => by simpa only [one_div] using
        (one_div_le_one_div_of_le (hη _ ht) (mono t ht)))
      (fun t ht => Finset.le_sup' (f := a) (mem_range.mpr ht)) hend step
  · intro k hk heq
    have q := mirror_constant_sum a c (Q k) k⁻¹ T (inv_pos.mpr hk).le hend
      (fun t ht => by simpa only [heq t ht] using step t ht)
    rw [hsum] at q
    simpa only [a, h.1, div_eq_mul_inv (divergence ψ u x₀) k] using q

end BanditRL.OnlineConvex

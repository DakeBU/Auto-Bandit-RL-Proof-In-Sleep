import BanditRLProof.OnlineExponentialPath

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, pp. 79–81.
Bound actual loss regret by the probability weighted second moment.
-/

open Finset BanditRL.OnlineGamma BanditRLProof.StochasticGradientBandit

noncomputable section

namespace BanditRL.OnlineEntropy.KLBoundary

theorem eg_run_linear {d : ℕ} [NeZero d] {η : ℝ}
    {ℓ : ℕ → (Fin d → ℝ) → ℝ} {x g : ℕ → Fin d → ℝ} {T : ℕ}
    (run : egRun η ℓ x g T) (u : Fin d → ℝ)
    (hu : u ∈ nonnegativeMassSimplex d 1) :
    (∑ t ∈ range T, (ℓ t (x t) - ℓ t u)) ≤
      ∑ t ∈ range T, ∑ j, g t j * (egPredict (fun _ => η⁻¹) g t j - u j) := by
  refine sum_le_sum fun t ht => ?_
  have he := mem_range.mp ht
  rw [← eg_run_predict run t he.le]
  have hh := (run.2.2 t he).2.1 u hu
  have hneg : (∑ j, g t j * (u j - x t j)) = -(∑ j, g t j * (x t j - u j)) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [hneg] at hh
  linarith only [hh]

theorem eg_run_weighted {d : ℕ} [NeZero d] {η : ℝ}
    {ℓ : ℕ → (Fin d → ℝ) → ℝ} {x g : ℕ → Fin d → ℝ} {T : ℕ}
    (run : egRun η ℓ x g T) (hg : ∀ t < T, ∀ j, 0 ≤ g t j)
    (u : Fin d → ℝ) (hu : u ∈ nonnegativeMassSimplex d 1) :
    (∑ t ∈ range T, (ℓ t (x t) - ℓ t u)) ≤
      Real.log d / η + η / 2 * ∑ t ∈ range T, ∑ j, g t j ^ 2 * x t j := by
  have hη := run.1
  rcases Nat.eq_zero_or_pos T with hT|hT
  · subst T
    have hd : (1:ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
    simpa using div_nonneg (Real.log_nonneg hd) hη.le
  let a := fun _ : ℕ => η⁻¹
  have hw := weighted_regret a g T hT (fun _ _ => inv_pos.mpr hη)
    (fun _ _ _ => le_rfl) hg u hu
  apply (eg_run_linear run u hu).trans
  apply hw.trans
  apply add_le_add
  · have he := (entropy_range u hu).2
    change η⁻¹ * (entropy u + Real.log d) ≤ _
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hη.le)
  · rw [mul_sum]
    refine sum_le_sum fun t ht => ?_
    rw [eg_run_predict run t (mem_range.mp ht).le]
    dsimp [a]
    apply le_of_eq
    field_simp

theorem eg_run_square {d : ℕ} [NeZero d] {η : ℝ}
    {ℓ : ℕ → (Fin d → ℝ) → ℝ} {x g : ℕ → Fin d → ℝ} {T : ℕ}
    (run : egRun η ℓ x g T) (t : ℕ) (ht : t < T)
    {L : ℝ} (hL : ∀ j, |g t j| ≤ L) :
    (∑ j, g t j ^ 2 * x t j) ≤ L ^ 2 := by
  have h := (run.2.2 t ht).1
  calc
    _ ≤ ∑ j, L ^ 2 * x t j := by
      refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (h.1 j)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hL j) 2
    _ = L ^ 2 := by rw [← mul_sum,h.2,mul_one]

end BanditRL.OnlineEntropy.KLBoundary

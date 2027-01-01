import BanditRLProof.OnlineLogisticRay

/-!
Francesco Orabona, arXiv 1912.13213v10, Example 3.5 and Problem 3.1, pp. 26 and 33.
Deterministic comparison for the quadratic penalty in Example 3.5. A feasible point gives a bound independent of the existence of an unregularized solution. The stochastic update is separate.
-/

open Finset
open scoped Classical

noncomputable section
namespace BanditRL.OnlineTraining

theorem log_ray_budget {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) (T : ℕ) (ht : 0 < T) :
    ‖u + Real.log (Real.sqrt (T : ℝ)) • v‖^2 ≤
      2 * ‖u‖^2 + (Real.log (T : ℝ))^2 / 2 * ‖v‖^2 := by
  have h := norm_add_le u (Real.log (Real.sqrt (T : ℝ)) • v)
  have ht' : (0:ℝ) < T := Nat.cast_pos.mpr ht
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  rw [norm_smul, Real.norm_eq_abs, Real.log_sqrt ht'.le]
  have ha : |Real.log (T : ℝ) / 2| ^ 2 = Real.log (T : ℝ)^2 / 4 := by
    rw [sq_abs, div_pow]
    norm_num
  nlinarith only [sq_nonneg (‖u‖ - |Real.log (T : ℝ) / 2| * ‖v‖),
    congrArg (fun x : ℝ => x * ‖v‖^2) ha]

theorem logistic_comparator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} [NeZero N] (z : Fin N → E) (y : Fin N → ℝ)
    (R : ℝ) (hr : 0 ≤ R) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ T : ℕ, 0 < T → ∃ x : E,
      empirical (logisticLoss z y) x + R / (2 * Real.sqrt (T : ℝ)) * ‖x‖^2 ≤
        sInf (Set.range (empirical (logisticLoss z y))) + (a + b * (Real.log (T : ℝ))^2) / Real.sqrt (T : ℝ) := by
  obtain ⟨u,v,C,hc,h⟩ := logistic_ray z y
  refine ⟨C + R * ‖u‖^2, R / 4 * ‖v‖^2, by positivity, by positivity, fun T ht =>
    ⟨u + Real.log (Real.sqrt (T : ℝ)) • v, ?_⟩⟩
  have h1 : (1:ℝ) ≤ T := by exact_mod_cast ht
  have hp : (0:ℝ) < T := Nat.cast_pos.mpr ht
  have hq : 0 < Real.sqrt (T : ℝ) := by positivity
  have hl : 0 ≤ Real.log (Real.sqrt (T : ℝ)) := by
    rw [Real.log_sqrt hp.le]
    exact div_nonneg (Real.log_nonneg h1) (by norm_num)
  have hray := h _ hl
  rw [Real.exp_neg,Real.exp_log hq] at hray
  refine (add_le_add hray (mul_le_mul_of_nonneg_left (log_ray_budget u v T ht)
    (show 0 ≤ R / (2 * Real.sqrt (T : ℝ)) by positivity))).trans_eq ?_
  ring

end BanditRL.OnlineTraining

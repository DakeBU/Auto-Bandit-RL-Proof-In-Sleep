import BanditRLProof.OnlineGapRecurrence
open Finset
noncomputable section
open BanditRL.OnlineAdaptiveEnergy
namespace Tests.GapRecurrenceCanary

theorem first_jump :
    stepCondition (fun _ => 1) (fun i => if i = 0 then 0 else 2) 2 0 0 ∧
    Real.sqrt ((2:ℝ)^2 + 0) = 2 := by
  norm_num [stepCondition,Real.sqrt_eq_iff_mul_self_eq]

theorem no_jump_after_zero_loss (a D : ℕ → ℝ) (b c : ℝ) (i : ℕ)
    (h : stepCondition a D b c i) (hm : D i ≤ D (i+1)) (hz : a i = 0) :
    D (i+1) = D i := by
  exact le_antisymm (by simpa [hz] using h.1) hm

theorem second_cap :
    ¬stepCondition (fun _ => 1) (fun i => if i = 0 then 1 else 2) 2 1 0 := by
  norm_num [stepCondition]

theorem empty_prefix (a L : ℕ → ℝ) (α : ℝ) (ha : 0 < α) (hz : L 0 = 0) :
    α^2 * L 0 ≤ Real.sqrt ((4 + α^2) * ∑ i ∈ range 0, (a i)^2) := by
  exact parameter_bound a L α 0 ha hz (by simp)

end Tests.GapRecurrenceCanary

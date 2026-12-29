import BanditRLProof.OnlinePowerSize
open Finset
open Set
noncomputable section
open BanditRL.OnlineLearning.GroupNorm
namespace Tests.OnlinePowerSizeCanary

theorem one_power {I : Type*} [Fintype I] (x : I → ℝ) :
    powerSize 1 x = ∑ i, |x i| := by simp [powerSize]

theorem square_branch {I : Type*} [Fintype I] (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) :
    squareOrthant (powerSize 2) x = ∑ i, x i := by
  rw [orthant_half 2 x hx,div_self (by norm_num : (2:ℝ) ≠ 0),one_power]
  exact sum_congr rfl (fun i _ => abs_of_nonneg (hx i))

theorem fractional_power {I : Type*} [Fintype I] :
    orthantTriangle (powerSize (I := I) (5/2)) :=
  power_orthant (by norm_num)

end Tests.OnlinePowerSizeCanary

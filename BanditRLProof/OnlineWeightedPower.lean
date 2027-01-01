import BanditRLProof.OnlinePowerSize
/-!
Orabona v10, Corollary 7.22 on printed page 116.
Auxiliary estimate for the second-order terms. The exponent two case has equality even at zero.
-/

open Finset
open Set
noncomputable section
namespace BanditRL.OnlineLearning.GroupNorm

/-- Sum of the absolute coordinate powers before taking the root. -/
def powerEnergy {I : Type*} [Fintype I] (p : ℝ) (x : I → ℝ) : ℝ :=
  ∑ i, |x i| ^ p

theorem power_pair {p : ℝ} (hp : 2 < p) :
    Real.HolderConjugate (p/(p-2)) (p/2) := by
  have h : 0 < p-2 := by linarith
  have h0 : 0 < p := by linarith
  rw [Real.holderConjugate_iff]
  refine ⟨(lt_div_iff₀ h).mpr (by linarith),?_⟩
  rw [inv_div,inv_div,← add_div,sub_add_cancel,div_self h0.ne']

theorem power_weight_sum {I : Type*} [Fintype I] {p : ℝ} (hp : 2 < p)
    (x : I → ℝ) :
    (∑ i, (|x i| ^ (p-2)) ^ (p/(p-2))) ^ (1/(p/(p-2))) =
      (powerEnergy p x) ^ (1-2/p) := by
  have h : 0 < p-2 := by linarith
  have h0 : 0 < p := by linarith
  rw [one_div,inv_div,sub_div,div_self h0.ne',powerEnergy]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← Real.rpow_mul (abs_nonneg _),mul_div_cancel₀ _ h.ne']

theorem power_increment_sum {I : Type*} [Fintype I] (p : ℝ) (h : I → ℝ) :
    (∑ i, ((h i)^2) ^ (p/2)) ^ (1/(p/2)) = (powerSize p h)^2 := by
  rw [power_square,show 1 / (p/2) = 2/p by ring]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [← sq_abs (h i),← Real.rpow_natCast_mul (abs_nonneg _)]
  push_cast
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem weighted_endpoint {I : Type*} [Fintype I] (x h : I → ℝ) :
    (∑ i, |x i| ^ ((2:ℝ)-2) * (h i)^2) =
      (powerEnergy 2 x) ^ (1 - (2:ℝ)/2) * (powerSize 2 h)^2 := by
  rw [← power_increment_sum]
  norm_num

theorem weighted_power :
  ∀ {I : Type*} [Fintype I] {p : ℝ}, 2 ≤ p → ∀ x h : I → ℝ,
    (∑ i, |x i| ^ (p-2) * (h i)^2) ≤
      (powerEnergy p x) ^ (1 - 2/p) * (powerSize p h)^2 := by
  intro I _ p hp x h
  rcases hp.eq_or_lt with he|hlt
  · subst p
    exact (weighted_endpoint x h).le
  have hh := Real.inner_le_Lp_mul_Lq_of_nonneg univ
    (f := fun i => |x i| ^ (p-2)) (g := fun i => (h i)^2)
    (power_pair hlt) (fun i _ => by positivity) (fun i _ => sq_nonneg _)
  rw [power_weight_sum hlt x,power_increment_sum p h] at hh
  exact hh

end BanditRL.OnlineLearning.GroupNorm

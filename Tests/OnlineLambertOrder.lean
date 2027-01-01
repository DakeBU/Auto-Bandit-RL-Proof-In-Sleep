import BanditRLProof.OnlineLambertOrder
import Mathlib.Tactic

open BanditRL.OnlineConvex
open scoped NNReal
noncomputable section
namespace Tests.OnlineLambertOrderCanary

open BanditRL.OnlineLower

theorem order_zero :
    (0:ℝ)*Real.exp 0 ≤ 2*Real.exp 2 :=
  (product_exp_order _ _ le_rfl (by norm_num)).2 (by norm_num)

theorem ordered_exponential :
    ¬ (3:ℝ)*Real.exp 3 ≤ 2*Real.exp 2 := by
  rw [product_exp_order _ _ (by norm_num) (by norm_num)]
  norm_num

theorem inverse_at_origin :
    (lambertW 0 : ℝ) = 0 := by
  have h := (lambertW_spec 0).1
  simpa [Real.exp_ne_zero] using h

theorem inverse_order :
    (lambertW 1 : ℝ) ≤ lambertW 2 :=
  nonnegative_lambert_order _ _ (by norm_num)

theorem root_positive : 0 < Real.sqrt (Real.exp 1) := by
  rw [root_e_eq]
  exact Real.exp_pos _

end Tests.OnlineLambertOrderCanary

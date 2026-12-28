import BanditRLProof.OnlineLambertLimit
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.8, p. 58.
Compare nonnegative arguments and values of the Lambert W function.
-/

open BanditRL.OnlineConvex
open scoped NNReal
noncomputable section
namespace BanditRL.OnlineLower

theorem product_exp_order (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x*Real.exp x ≤ y*Real.exp y ↔ x ≤ y := by
  have sm : StrictMonoOn (fun t : ℝ => t*Real.exp t) (Set.Ici 0) := by
    intro r hr s hs hrs
    exact (mul_lt_mul_of_pos_right hrs (Real.exp_pos r)).trans_le
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hrs.le) hs)
  exact sm.le_iff_le hx hy

theorem nonnegative_lambert_order (x y : ℝ≥0) (h : x ≤ y) :
    (lambertW x : ℝ) ≤ lambertW y := by
  apply (product_exp_order _ _ (lambertW x).property (lambertW y).property).mp
  exact (lambertW_spec x).1.le.trans ((show (x:ℝ) ≤ y from h).trans (lambertW_spec y).1.ge)

theorem root_e_eq : Real.sqrt (Real.exp 1) = Real.exp (1/2) := by
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (Real.exp_pos _).le).mp
  rw [Real.sq_sqrt (Real.exp_pos _).le,sq,← Real.exp_add]
  norm_num

end BanditRL.OnlineLower

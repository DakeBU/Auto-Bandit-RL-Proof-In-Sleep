import BanditRLProof.OnlineBoxScaling
import Tests.OnlineBoxPath
import Tests.OnlineBoxResponse
import Tests.OnlineBoxProjection
import Tests.OnlineBoxLinear
import Tests.OnlineBoxRegret
import Mathlib.Tactic

open Set Finset BanditRL BanditRL.OnlineConvex BanditRL.OnlineSubgradientPolicy
open scoped InnerProductSpace
noncomputable section
namespace Tests.OnlineBoxScalingCanary

open BanditRL.OnlineAdaGrad Tests.OnlineBoxPathCanary Tests.OnlineBoxResponseCanary Tests.OnlineBoxProjectionCanary Tests.OnlineBoxLinearCanary Tests.OnlineBoxRegretCanary

theorem idle_scale (c : ℝ) (hc : 0 < c) (t : ℕ) :
    axisRate 0 1 (fun _ => c * 0) t * (c * 0) = axisRate 0 1 (fun _ => 0) t * 0 :=
  scaled_axis_product _ _ (fun _ => 0) _ hc t

theorem two_factors (g : ℕ → EuclideanSpace ℝ Bool) (t : ℕ) :
    boxPath 0 (fun _ => 1) 0
        (fun j => WithLp.toLp 2 fun i => (if i then 3 else 5) * g j i) t =
      boxPath 0 (fun _ => 1) 0 g t := by
  exact box_coordinate_scale_free 0 (fun _ => 1) 0 (fun i : Bool => if i then 3 else 5)
    (fun i => by cases i <;> norm_num) g t

theorem common_factor : CommonScaleFree (boxPath low high (level (1/2))) :=
  common_scale_of_coordinate _ (box_coordinate_scale_free _ _ _)

theorem second_clip (c : ℝ) (hc : 0 < c) :
    boxPath low high (level (1/2)) (signal c) 2 () =
      Real.sqrt 2 * c / (2 * Real.sqrt (1+c^2)) := by
  have hp : 0 < Real.sqrt (1+c^2) := by positivity
  have hr := Real.sq_sqrt (show 0 ≤ 1+c^2 by positivity)
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have he : Real.sqrt 2 * c / (2 * Real.sqrt (1+c^2)) ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]
    have hb : (Real.sqrt 2 * c)^2 ≤ (2 * Real.sqrt (1+c^2))^2 := by
      rw [mul_pow,mul_pow,hr,hs]
      nlinarith [sq_nonneg c]
    nlinarith [show 0 ≤ Real.sqrt 2 * c by positivity]
  rw [algorithm_4_1_step,first_clip]
  norm_num [signal,level,low,high,axisRate,Finset.sum_range_succ,hc.ne']
  rw [show Real.sqrt 2 / (2 * Real.sqrt (1+c^2)) * c =
    Real.sqrt 2 * c / (2 * Real.sqrt (1+c^2)) by ring,min_eq_left he,max_eq_left (by positivity)]

theorem time_varying_changes_output :
    boxPath low high (level (1/2)) (signal 1) 2 ≠ boxPath low high (level (1/2)) (signal 2) 2 := by
  intro h
  have e := congrArg (fun v : Line => v ()) h
  dsimp only at e
  rw [second_clip 1 zero_lt_one,second_clip 2 (by norm_num)] at e
  have eq := congrArg (fun x : ℝ => x^2) e
  simp only [div_pow,mul_pow,Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),
    Real.sq_sqrt (show (0:ℝ) ≤ 1+1^2 by norm_num),Real.sq_sqrt (show (0:ℝ) ≤ 1+2^2 by norm_num)] at eq
  norm_num at eq

end Tests.OnlineBoxScalingCanary

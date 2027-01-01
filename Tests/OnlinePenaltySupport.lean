import BanditRLProof.OnlinePenaltySupport
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace Tests.OnlinePenaltySupportCanary

open BanditRL.OnlineTraining

def bend (x : ℝ) := |x-1|
def tilted (x : ℝ) : EReal := ((2/2*x^2 + bend x : ℝ) : EReal)

theorem plus_slope (x : ℝ) (hx : 1 ≤ x) :
    (1 : ℝ) ∈ SourceSubdifferential (fun y => (bend y : EReal)) x := by
  intro z
  rw [← EReal.coe_add,EReal.coe_le_coe_iff]
  simp only [bend,abs_of_nonneg (sub_nonneg.mpr hx),show ∀ a b : ℝ, inner ℝ a b = a*b from fun a b => RCLike.inner_apply' a b, one_mul]
  linarith [le_abs_self (z-1)]

theorem minus_slope (x : ℝ) (hx : x ≤ 1) :
    (-1 : ℝ) ∈ SourceSubdifferential (fun y => (bend y : EReal)) x := by
  intro z
  rw [← EReal.coe_add,EReal.coe_le_coe_iff]
  simp only [bend,abs_of_nonpos (sub_nonpos.mpr hx),show ∀ a b : ℝ, inner ℝ a b = a*b from fun a b => RCLike.inner_apply' a b]
  linarith [neg_le_abs (z-1)]

theorem bend_support (x : ℝ) :
    ∃ g ∈ SourceSubdifferential (fun z => (bend z : EReal)) x, ‖g‖ ≤ 1 := by
  rcases le_total 1 x with h | h
  · exact ⟨1,plus_slope x h,by norm_num⟩
  · exact ⟨-1,minus_slope x h,by norm_num⟩

theorem bend_data : SubdifferentiableOn fullSpace (fun z => (bend z : EReal)) := by
  refine ⟨⟨fun _ => EReal.coe_ne_bot _,0,_,rfl⟩,?_⟩
  intro x _
  obtain ⟨b,hb,_⟩ := bend_support x
  exact ⟨b,hb⟩

theorem as_tilted : tilted = fun z : ℝ => ((2/2*‖z‖^2 + bend z : ℝ) : EReal) := by
  funext z
  rw [Real.norm_eq_abs,sq_abs]
  rfl

theorem tilted_global : SubdifferentiableOn fullSpace tilted := by
  rw [as_tilted]
  exact penalty_global 2 (by norm_num) bend bend_data

theorem at_kink_low : (1 : ℝ) ∈ SourceSubdifferential tilted 1 := by
  rw [as_tilted]
  convert penalty_push 2 (by norm_num) bend 1 (-1) (minus_slope 1 le_rfl) using 1
  norm_num

theorem at_kink_high : (3 : ℝ) ∈ SourceSubdifferential tilted 1 := by
  rw [as_tilted]
  convert penalty_push 2 (by norm_num) bend 1 1 (plus_slope 1 le_rfl) using 1
  norm_num

theorem expansion_test :
    (2 : ℝ)/2 * ‖(3:ℝ)‖^2 =
      2/2 * ‖(1:ℝ)‖^2 + inner ℝ ((2:ℝ) • (1:ℝ)) (3-1) + 2/2 * ‖(3:ℝ)-1‖^2 :=
  penalty_expansion 2 1 3

end Tests.OnlinePenaltySupportCanary

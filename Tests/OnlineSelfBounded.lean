import BanditRLProof.OnlineSelfBounded
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
noncomputable section
namespace Tests.OnlineSelfBoundedCanary

open BanditRL.OnlineSmallLoss

def sqCost (x : ℝ) : EReal := ((x^2 : ℝ) : EReal)
def pointCost (x : ℝ) : EReal := if x = 0 then ((3:ℝ):EReal) else ⊤

theorem point_lower (y : ℝ) : ((3 : ℝ) : EReal) ≤ pointCost y := by
  unfold pointCost
  split <;> simp

theorem point_proper : SourceProper pointCost := by
  refine ⟨fun x => ?_, 0, 3, by simp [pointCost]⟩
  exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 3) (point_lower x))

theorem point_floor :
    (((⨅ y, pointCost y).toReal : ℝ) : EReal) = ⨅ y, pointCost y :=
  finite_floor pointCost point_proper ⟨3,point_lower⟩

theorem point_exact : (⨅ y, pointCost y).toReal = 3 := by
  apply EReal.coe_eq_coe_iff.mp
  rw [point_floor]
  exact le_antisymm ((iInf_le pointCost 0).trans (by simp [pointCost])) (le_iInf point_lower)

theorem wrong_order : (pointCost 1).toReal < (⨅ y, pointCost y).toReal := by
  rw [point_exact]
  norm_num [pointCost]

theorem sq_lower (y : ℝ) : 0 ≤ sqCost y := by
  unfold sqCost
  exact_mod_cast sq_nonneg y

theorem sq_floor : (⨅ y, sqCost y) = 0 :=
  le_antisymm ((iInf_le sqCost 0).trans (by simp [sqCost])) (le_iInf sq_lower)

theorem sq_support (x : ℝ) : 2*x ∈ SourceSubdifferential sqCost x := by
  intro y
  simp only [sqCost, ← EReal.coe_add, EReal.coe_le_coe_iff, show ∀ a b : ℝ, inner ℝ a b = a*b from fun a b => RCLike.inner_apply' a b]
  nlinarith [sq_nonneg (y-x)]

theorem sq_only (x g : ℝ) (hg : g ∈ SourceSubdifferential sqCost x) : g = 2*x := by
  have h := hg (g/2)
  simp only [sqCost, ← EReal.coe_add, EReal.coe_le_coe_iff, show ∀ a b : ℝ, inner ℝ a b = a*b from fun a b => RCLike.inner_apply' a b] at h
  nlinarith [sq_nonneg (g-2*x)]

theorem sq_self : SelfBoundedOn (fun z => ‖z‖) sqCost univ 2 := by
  refine ⟨⟨norm_nonneg,fun _ => norm_eq_zero,fun r x => norm_smul r x,norm_add_le⟩,
    ⟨fun z => ne_of_gt (lt_of_lt_of_le (by simp : (⊥ : EReal) < 0) (sq_lower z)),
      0,0,by simp [sqCost]⟩, ⟨0,fun y => by simpa using sq_lower y⟩,
    fun x _ => ⟨2*x,sq_support x⟩,?_⟩
  intro x _ g hg
  rw [euclidean_dual, sq_only x g hg, sq_floor]
  simp only [sqCost,EReal.toReal_coe,EReal.toReal_zero,sub_zero,Real.norm_eq_abs,sq_abs]
  exact le_of_eq (by ring)

theorem gap_at_one : (⨅ y, sqCost y).toReal ≤ (sqCost 1).toReal :=
  (self_gap _ sqCost _ 2 sq_self 1 (mem_univ _)).2

end Tests.OnlineSelfBoundedCanary

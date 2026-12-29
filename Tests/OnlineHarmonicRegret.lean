import BanditRLProof.OnlineHarmonicRegret
import Tests.OnlineCurvedStep
import Tests.OnlineCurvedRegret
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex
open scoped NNReal
noncomputable section
namespace Tests.OnlineHarmonicRegretCanary

open BanditRL.OnlineSubgradientPolicy Tests.OnlineCurvedStepCanary Tests.OnlineCurvedRegretCanary

theorem sq_open :
    ∃ U, IsOpen U ∧ board.carrier ⊆ U ∧ SourceLipschitzOn sqCost U 3 := by
  refine ⟨Ioo (-(1/2):ℝ) (3/2),isOpen_Ioo,?_,fun _ _ => ⟨_,rfl⟩,?_⟩
  · intro x hx
    change x ∈ Icc (0:ℝ) 1 at hx
    constructor <;> linarith [hx.1,hx.2]
  · intro x hx y hy
    have hh : |x+y| ≤ (3:ℝ) := by
      rw [abs_le]
      constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
    norm_num only [sqCost,EReal.toReal_coe,Real.norm_eq_abs,NNReal.coe_ofNat]
    rw [sq_sub_sq,abs_mul]
    exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)

theorem every_support (g : ℝ) (hg : g ∈ SourceSubdifferential sqCost 1) : ‖g‖ ≤ 3 := by
  simpa using support_open board sqCost 3 sq_open 1 ⟨by norm_num,le_rfl⟩ g hg

def kink (x : ℝ) : EReal := ((|x|-x : ℝ) : EReal)

theorem flat_on_board : SourceLipschitzOn kink board.carrier 0 := by
  refine ⟨fun _ _ => ⟨_,rfl⟩,?_⟩
  intro x hx y hy
  change x ∈ Icc (0:ℝ) 1 at hx
  change y ∈ Icc (0:ℝ) 1 at hy
  simp [kink,abs_of_nonneg hx.1,abs_of_nonneg hy.1]

theorem boundary_support : (-2:ℝ) ∈ SourceSubdifferential kink 0 := by
  intro y
  simp only [kink,← EReal.coe_add,EReal.coe_le_coe_iff,scalar_inner,abs_zero]
  linarith [neg_le_abs y]

theorem no_open_extension :
    ¬ ∃ U, IsOpen U ∧ board.carrier ⊆ U ∧ SourceLipschitzOn kink U 0 := by
  intro h
  have hh := support_open board kink 0 h 0 ⟨le_rfl,by norm_num⟩ _ boundary_support
  norm_num at hh

theorem one_harmonic :
    (∑ t ∈ range 1, (2:ℝ)^2 / (∑ _i ∈ range (t+1), (2:ℝ))) / 2 ≤ 1 := by
  have h := harmonic_cost 2 2 (by norm_num) 1 (fun _ => 2) (fun _ _ => le_rfl)
  norm_num at h ⊢

theorem selected_rate (T : ℕ) :
    regret board stepTwo sampleLoss 1 doubled 0 T ≤ 1 + Real.log T := by
  have hb (t : ℕ) (_ht : t < T) : ‖selected board stepTwo sampleLoss 1 doubled t‖ ≤ 2 := by
    have h := output_mem board stepTwo sampleLoss 1 doubled (show (1:ℝ) ∈ board.carrier from
      ⟨by norm_num,le_rfl⟩) t
    change output board stepTwo sampleLoss 1 doubled t ∈ Icc (0:ℝ) 1 at h
    change ‖2 * output board stepTwo sampleLoss 1 doubled t‖ ≤ 2
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [h.1,h.2]
  have h := bounded_regret board 2 (by norm_num) sampleLoss 1 doubled T ⟨by norm_num,le_rfl⟩
    (fun _ _ => sq_valid) (fun _ _ => sq_curvature) (prefix_legal T) 2 hb 0 ⟨le_rfl,by norm_num⟩
  norm_num at h
  exact h

end Tests.OnlineHarmonicRegretCanary

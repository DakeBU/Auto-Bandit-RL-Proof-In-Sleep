import BanditRLProof.OnlineProjectedConversion
import Tests.OnlineProjectedSampling
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace Tests.OnlineProjectedConversionCanary

open BanditRL.OnlineTraining Tests.OnlineProjectedSamplingCanary

def single : Domain (E := ℝ) :=
  ⟨{0},Set.singleton_nonempty _,isClosed_singleton,convex_singleton _⟩
def zeroSample (_x : ℝ) (_i : Fin 2) : ℝ := 0

theorem zero_global (i : Fin 2) :
    SubdifferentiableOn fullSpace (fun x => (zeroSample x i : EReal)) := by
  refine ⟨⟨fun _ => EReal.coe_ne_bot _,0,_,rfl⟩,?_⟩
  intro x _
  refine ⟨0,?_⟩
  intro y
  simp [zeroSample]

theorem zero_measure : Measurable (fun r : ℝ × Fin 2 => zeroSample r.1 r.2) :=
  measurable_const

theorem one_modulus (i : Fin 2) :
    curvature (fun x => (zeroSample x i : EReal)) single.carrier 1 := by
  refine ⟨single.convex,?_⟩
  intro x hx y hy a ha hb
  change x = (0:ℝ) at hx
  change y = (0:ℝ) at hy
  simp [zeroSample,hx,hy]

theorem zero_norm (i : Fin 2) (x : ℝ) (_hx : x ∈ single.carrier) (g : ℝ)
    (hg : g ∈ SourceSubdifferential (fun v => (zeroSample v i : EReal)) x) :
    ‖g‖ ≤ 0 := by
  have h := hg (x+g)
  rw [add_sub_cancel_left,real_inner_self_eq_norm_sq,← EReal.coe_add,EReal.coe_le_coe_iff] at h
  unfold zeroSample at h
  by_contra! hp
  linarith [sq_pos_of_pos hp]

theorem zero_fit (η : ℕ → ℝ) :
    projectedGap single zeroSample indexWeight η 0 canonicalPolicy 3 0 = 0 := by
  simp [projectedGap,zeroSample,empirical]

theorem finite_conversion (η : ℕ → ℝ) :
    projectedGap single zeroSample indexWeight η 0 canonicalPolicy 3 0 ≤
      (∫ ω : Fin 3 → Fin 2, regret single η (tapeLoss zeroSample indexWeight ω) 0
        canonicalPolicy 0 3 ∂Measure.pi (fun _ : Fin 3 => (PMF.uniformOfFintype (Fin 2)).toMeasure)) /
        (∑ t ∈ range 3, indexWeight t) :=
  projected_conversion single zeroSample zero_global zero_measure (by decide : 0 < 3)
    indexWeight (fun i _ => index_positive i) η 0 rfl canonicalPolicy 0 rfl

end Tests.OnlineProjectedConversionCanary

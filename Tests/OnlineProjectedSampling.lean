import BanditRLProof.OnlineProjectedSampling
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace Tests.OnlineProjectedSamplingCanary

open BanditRL.OnlineTraining

def binary (x : ℝ) (i : Fin 2) : ℝ := if i = 0 then x^2 else (x-1)^2
def box : Domain (E := ℝ) :=
  ⟨Set.Icc 0 1,⟨0,by norm_num⟩,isClosed_Icc,convex_Icc 0 1⟩
def leftTape : Fin 2 → Fin 2 := fun _ => 0
def switchTape : Fin 2 → Fin 2 := id

theorem old_gap (T : ℕ) (η : ℝ) :
    projectedGap fullSpace binary indexWeight (fun _ => η) 0 canonicalPolicy T 0 =
      trainingGap binary indexWeight indexWeight η canonicalPolicy T 0 :=
  projected_full binary indexWeight η canonicalPolicy T 0

theorem unequal_tapes : leftTape 1 ≠ switchTape 1 := by decide

theorem same_second (p : SupportPolicy (E := ℝ)) (η : ℕ → ℝ) :
    output box η (tapeLoss binary indexWeight leftTape) 0 p 1 =
      output box η (tapeLoss binary indexWeight switchTape) 0 p 1 := by
  apply projected_prefix box binary indexWeight η 0 p 1 (by decide)
  intro i hi
  apply Fin.ext
  change 0 = i.val
  omega

theorem initial_only (η : ℕ → ℝ) (ω ω' : Fin 1 → Fin 2) :
    output box η (tapeLoss binary indexWeight ω) 0 canonicalPolicy 0 =
      output box η (tapeLoss binary indexWeight ω') 0 canonicalPolicy 0 :=
  projected_prefix box binary indexWeight η 0 canonicalPolicy 0 (by decide) ω ω'
    (fun _ h => False.elim (Nat.not_lt_zero _ h))

theorem stays_inside (η : ℕ → ℝ) (p : SupportPolicy (E := ℝ)) :
    (range 2).centerMass indexWeight (output box η (tapeLoss binary indexWeight switchTape) 0 p)
      ∈ box.carrier :=
  projected_feasible box binary (by decide : 0 < 2) indexWeight (fun t _ => index_positive t)
    η 0 ⟨le_rfl,by norm_num⟩ p switchTape

theorem binary_risk (x : ℝ) : empirical binary x = (x^2+(x-1)^2)/2 := by
  norm_num [empirical,binary,Fin.sum_univ_two]

theorem first_risk (η : ℕ → ℝ) :
    projectedGap box binary indexWeight η 0 canonicalPolicy 1 (1/2) = 1/4 := by
  have h (ω : Fin 1 → Fin 2) :
      (range 1).centerMass indexWeight (output box η (tapeLoss binary indexWeight ω) 0
        canonicalPolicy) = 0 := by simp [Finset.centerMass,output_zero]
  unfold projectedGap
  simp only [h,binary_risk]
  norm_num [integral_const]

end Tests.OnlineProjectedSamplingCanary

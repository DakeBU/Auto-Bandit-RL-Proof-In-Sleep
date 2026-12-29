import BanditRLProof.OnlineTrainingSchedules
import Tests.OnlineHingeTraining
import Tests.OnlineTrainingAverages
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)

noncomputable section
namespace Tests.OnlineTrainingSchedulesCanary

open BanditRL.OnlineTraining Tests.OnlineHingeTrainingCanary Tests.OnlineTrainingAveragesCanary

def invroot (t : ℕ) := 1 / Real.sqrt ((t : ℝ) + 1)

theorem first_schedule :
    trainingGap (labeledHinge feature tags) (fun _ => 1) (fun _ => 1)
      (1 / Real.sqrt 2) canonicalPolicy 2 1 ≤ 1 / Real.sqrt 2 := by
  have h := example_3_2 (T := 2) (by decide) feature tags tags_binary 1 norm_feature
    zero_lt_one canonicalPolicy
    (legal_run _ _ (fun _ _ => zero_lt_one) _ (canonicalPolicy_legal _)) 1
  norm_num at h ⊢
  refine h.trans (le_of_eq ?_)
  ring

theorem next_schedule :
    trainingGap (labeledHinge feature tags) invroot invroot 1 canonicalPolicy 2 1 ≤
      (2 + Real.log 2) / (4 * Real.sqrt 3 - 4) := by
  have h := example_3_3 (T := 2) (by decide) feature tags tags_binary 1 norm_feature
    zero_lt_one canonicalPolicy
    (legal_run _ _ (fun _ _ => by positivity) _ (canonicalPolicy_legal _)) 1
  have H := h.1.trans h.2
  unfold invroot
  norm_num at H ⊢
  exact H

theorem one_draw :
    trainingGap (labeledHinge feature tags) invroot invroot 1 canonicalPolicy 1 1 = 1 / 3 := by
  unfold trainingGap
  rw [empirical_at_one]
  norm_num [Finset.centerMass, Finset.sum_range_succ, output_zero, empirical, labeledHinge,
    sourceHinge]

theorem risk_interval (x : ℝ) (h : -1 ≤ x) (h' : x ≤ 1) :
    empirical (labeledHinge feature tags) x = 1 - x / 3 := by
  norm_num [empirical, labeledHinge, sourceHinge, feature, tags, Fin.sum_univ_succ,
    show ∀ a b : ℝ, inner ℝ a b = a*b from fun a b => RCLike.inner_apply' a b,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide]
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

theorem reciprocal_point (ω : Fin 2 → Fin 3) :
    (range 2).centerMass invroot (output fullSpace (fun _ => 1)
      (tapeLoss (labeledHinge feature tags) invroot ω) 0 canonicalPolicy) =
        (Real.sqrt 2 - 1) * tags (ω 0) := by
  have hp : output fullSpace (fun _ => 1) (tapeLoss (labeledHinge feature tags) invroot ω)
      0 canonicalPolicy 1 = tags (ω 0) := by
    rw [← first_update ω canonicalPolicy (canonicalPolicy_legal _)]
    apply output_prefix _ _ _ _ _ _ _ _ (fun _ _ => rfl)
    intro t ht
    have eq : t = 0 := by omega
    subst t
    funext x
    simp [tapeLoss, invroot, weights]
  simp only [Finset.centerMass, sum_range_succ, sum_range_zero, zero_add, hp, output_zero]
  norm_num [invroot]
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hadd : 0 < Real.sqrt 2 + 1 := by positivity
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem reciprocal_exact :
    trainingGap (labeledHinge feature tags) invroot invroot 1 canonicalPolicy 2 1 =
      (4 - Real.sqrt 2) / 9 := by
  let ρ := (PMF.uniformOfFintype (Fin 3)).toMeasure
  let g := fun i => empirical (labeledHinge feature tags) ((Real.sqrt 2 - 1) * tags i)
  have h := (measurePreserving_eval (fun _ : Fin 2 => ρ) 0).map_eq
  have hm : (∫ ω : Fin 2 → Fin 3, g (ω 0) ∂Measure.pi (fun _ : Fin 2 => ρ)) =
      (∫ i, g i ∂ρ) := by
    conv_rhs => rw [← h]
    rw [integral_map (measurable_pi_apply 0).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  unfold trainingGap
  simp_rw [reciprocal_point]
  rw [hm, empirical_at_one]
  unfold ρ
  rw [uniform_mean]
  have h2 : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have val (i : Fin 3) : g i = 1 - (Real.sqrt 2 - 1) * tags i / 3 := by
    apply risk_interval
    · rcases tags_binary i with e | e <;> rw [e] <;> linarith
    · rcases tags_binary i with e | e <;> rw [e] <;> linarith
  simp_rw [val]
  norm_num [tags, Fin.sum_univ_succ, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide]
  ring

end Tests.OnlineTrainingSchedulesCanary

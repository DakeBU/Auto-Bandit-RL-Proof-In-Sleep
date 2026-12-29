import BanditRLProof.OnlineHingeTraining
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)

noncomputable section
namespace Tests.OnlineHingeTrainingCanary

open BanditRL.OnlineTraining

def tags (i : Fin 3) : ℝ := if i = 2 then -1 else 1
def feature (_ : Fin 3) : ℝ := 1
def weights (t : ℕ) : ℝ := t + 1

theorem margin_segment :
    (-((1 : ℝ) / 2)) ∈ SourceSubdifferential
      (fun v => (labeledHinge feature tags v 0 : EReal)) 1 := by
  simp only [labeledHinge, feature, tags, show (0 : Fin 3) ≠ 2 by decide, if_false,
    one_smul, show (fun v : ℝ => (((sourceHinge 1 v).toReal) : EReal)) =
      sourceHinge (1 : ℝ) by funext v; simp [sourceHinge]]
  rw [example_2_27]
  norm_num

theorem inactive_feedback :
    SourceSubdifferential (sourceHinge (1 : ℝ)) 2 = {0} := by
  norm_num [example_2_27, show ∀ a b : ℝ, inner ℝ a b = a*b from fun a b => RCLike.inner_apply' a b]

theorem empirical_at_one :
    empirical (labeledHinge feature tags) 1 = 2 / 3 := by
  norm_num [empirical, labeledHinge, feature, tags, sourceHinge,
    Fin.sum_univ_succ, show ∀ a b : ℝ, inner ℝ a b = a*b from fun a b => RCLike.inner_apply' a b, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide]

theorem first_update (ω : Fin 2 → Fin 3) (p : SupportPolicy (E := ℝ))
    (hp : OracleLaw fullSpace p) :
    output fullSpace (fun _ => 1) (tapeLoss (labeledHinge feature tags) weights ω)
      0 p 1 = tags (ω 0) := by
  let L := tapeLoss (labeledHinge feature tags) weights ω
  have eq : L 0 = sourceHinge (tags (ω 0)) := by
    funext v
    simp [L, tapeLoss, weights, feature, labeledHinge, sourceHinge]
  have legal : ∀ t < 1, SubdifferentiableOn fullSpace (L t) := by
    intro t ht
    have ez : t = 0 := by omega
    subst t
    rw [eq]
    refine ⟨⟨fun _ => EReal.coe_ne_bot _, 0, _, rfl⟩, ?_⟩
    intro x _
    rw [example_2_27]
    split_ifs
    · exact Set.singleton_nonempty _
    · exact ⟨0,0,⟨le_rfl,zero_le_one⟩,by simp⟩
    · exact Set.singleton_nonempty _
  have hs := oracle_feedback fullSpace (fun _ => 1) L 0 p (Set.mem_univ _) 1 hp legal
    0 (by decide)
  rw [eq, output_zero, example_2_27] at hs
  simp only [inner_zero_right, sub_zero, not_lt.mpr zero_le_one, if_false,
    one_ne_zero, Set.mem_singleton_iff] at hs
  change output fullSpace (fun _ => 1) L 0 p (0+1) = _
  rw [output_succ, project_fullSpace, output_zero]
  simp only [one_smul, zero_sub, hs, neg_neg]

theorem weighted_point (ω : Fin 2 → Fin 3) (p : SupportPolicy (E := ℝ))
    (hp : OracleLaw fullSpace p) :
    (range 2).centerMass weights (output fullSpace (fun _ => 1)
      (tapeLoss (labeledHinge feature tags) weights ω) 0 p) = (2 / 3) * tags (ω 0) := by
  rw [Finset.centerMass, sum_range_succ, sum_range_succ (fun t =>
    weights t • output fullSpace (fun _ => 1)
      (tapeLoss (labeledHinge feature tags) weights ω) 0 p t) 1]
  rw [first_update ω p hp]
  norm_num [weights, output_zero, Finset.sum_range_succ]
  ring

theorem exact_training_gap (p : SupportPolicy (E := ℝ)) (hp : OracleLaw fullSpace p) :
    trainingGap (labeledHinge feature tags) weights weights 1 p 2 1 = 7 / 27 := by
  let ρ := (PMF.uniformOfFintype (Fin 3)).toMeasure
  let g := fun i => empirical (labeledHinge feature tags) (2 / 3 * tags i)
  have h := (measurePreserving_eval (fun _ : Fin 2 => ρ) 0).map_eq
  have hm : (∫ ω : Fin 2 → Fin 3, g (ω 0) ∂Measure.pi (fun _ : Fin 2 => ρ)) =
      (∫ i, g i ∂ρ) := by
    conv_rhs => rw [← h]
    rw [integral_map (measurable_pi_apply 0).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  unfold trainingGap
  simp_rw [weighted_point _ p hp]
  rw [hm, empirical_at_one]
  unfold ρ
  rw [uniform_mean]
  norm_num [g, empirical, labeledHinge, sourceHinge, feature, tags,
    Fin.sum_univ_succ, show ∀ a b : ℝ, inner ℝ a b = a*b from fun a b => RCLike.inner_apply' a b, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide]

theorem weighted_guarantee (p : SupportPolicy (E := ℝ)) (hp : OracleLaw fullSpace p) :
    trainingGap (labeledHinge feature tags) weights weights 1 p 2 1 ≤ 1 := by
  have hy (i : Fin 3) : tags i = -1 ∨ tags i = 1 := by
    unfold tags
    split <;> simp
  have hz (i : Fin 3) : ‖feature i‖ ≤ 1 := by simp [feature]
  have h := hinge_training_bound (T := 2) (by decide) feature tags hy 1 hz weights
    (fun t _ => by unfold weights; positivity) 1 zero_lt_one p hp 1
  norm_num [Finset.sum_range_succ, weights] at h
  exact h

end Tests.OnlineHingeTrainingCanary

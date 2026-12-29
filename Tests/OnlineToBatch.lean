import BanditRLProof.OnlineToBatch
import BanditRLProof.OnlineHuber
import Tests.OnlineIndependentQuery
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineToBatch
open scoped ENNReal
open BanditRL.OnlineLearning Tests.OnlineIndependentQueryCanary

noncomputable section

namespace Tests.OnlineToBatchCanary

abbrev lineSet := BanditRL.OnlineHuber.fullSpace (E := ℝ)

theorem support_identity :
    BanditRL.OnlineSubgradientDescent.SubdifferentiableOn lineSet (fun x => (x : EReal)) := by
  constructor
  · exact ⟨fun x => by simp, 0, 0, rfl⟩
  · intro x _
    refine ⟨1, ?_⟩
    intro y
    change (x : EReal) + (((y - x) * 1 : ℝ) : EReal) ≤ (y : EReal)
    rw [← EReal.coe_add]
    simp

theorem mean_identity :
    ConvexOn ℝ lineSet.carrier (fun x => ∫ _z : Bool, x ∂coin) := by
  simpa only [EReal.toReal_coe] using population_convex coin lineSet
    (fun x (_ : Bool) => (x : EReal)) (fun _ => support_identity)
    (fun _ _ => Integrable.of_finite)

def weights (t : ℕ) : ℝ := if t = 0 then 2 else 1
def twoPoints (t : ℕ) : ℝ := if t = 0 then -1 else 2

theorem unequal_weights :
    (range 2).centerMass weights twoPoints = 0 ∧
    comparatorRegret (fun t x => weights t * x ^ 2) twoPoints 1 2 = 3 := by
  norm_num [Finset.centerMass, sum_range_succ, weights, twoPoints, comparatorRegret]

theorem weighted_square_run :
    (∫ _ω : Bool, ∫ _z : Bool, ((range 2).centerMass weights twoPoints)^2 ∂coin ∂coin) ≤
      (∫ _z : Bool, (1 : ℝ)^2 ∂coin) +
        (∫ _ω : Bool, comparatorRegret (fun t x => weights t * x ^ 2) twoPoints 1 2 ∂coin) /
        (∑ t ∈ range 2, weights t) := by
  have hc : ConvexOn ℝ (Set.univ : Set ℝ) (fun x => ∫ _z : Bool, x^2 ∂coin) := by
    simp only [integral_const, probReal_univ, one_smul]
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    simp only [smul_eq_mul]
    have hdis := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))
    rw [show b = 1 - a by linarith] at hdis ⊢
    nlinarith
  have hw : ∀ t < 2, 0 < weights t := by
    intro t ht
    unfold weights
    split <;> norm_num
  have hrun := weighted_conversion (P := coin) (ρ := coin) (fun x (_ : Bool) => x^2)
    (measurable_fst.pow_const 2) (fun _ => id) (fun t _ => twoPoints t) weights 2
    (fun _ _ => measurable_id) (fun _ _ => Measure.map_id)
    (fun _ _ => measurable_const) (fun _ _ => indepFun_const_left _ _)
    (fun _ _ => Integrable.of_finite) Set.univ hc (by decide) hw
    (by simp) Integrable.of_finite (fun _ _ => Integrable.of_finite) 1 (Set.mem_univ _)
  exact hrun.2.2

theorem random_single_round :
    (∫ ω, observed ω ∂coin) ≤ (0 : ℝ) +
      (∫ ω, 3 * observed ω ∂coin) / 3 := by
  let ρ := coin.map (fun _ => ())
  haveI : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map measurable_const.aemeasurable
  have hpast : ∀ t < 1, ∃ A : Bool × (Fin t → Unit) → ℝ, Measurable A ∧
      ∀ ω, observed ω = A (ω, fun _ => ()) := by
    intro t _
    exact ⟨fun p => observed p.1, (measurable_of_finite observed).comp measurable_fst,
      fun _ => rfl⟩
  have hs : IndepFun id (fun _ : Bool => fun _ : Fin 1 => ()) coin :=
    indepFun_const_right _ _
  have hf : Measurable (fun p : ℝ × Unit => ((p.1 : ℝ) : EReal).toReal) := by
    simpa only [EReal.toReal_coe] using (measurable_fst : Measurable (@Prod.fst ℝ Unit))
  have hrun := theorem_3_1 (P := coin) (ρ := ρ) lineSet (fun x (_ : Unit) => (x : EReal))
    (fun _ => support_identity) hf (fun _ _ => Integrable.of_finite)
    (T := 1) id (fun _ _ => ()) (fun _ => observed) measurable_id
    (fun _ _ => measurable_const) iIndepFun.of_subsingleton hs hpast
    (fun _ _ => rfl) (fun _ => 3) (by decide) (fun _ _ => by norm_num)
    (Filter.Eventually.of_forall (fun _ _ _ => Set.mem_univ _))
    (fun _ _ => Integrable.of_finite) Integrable.of_finite (0 : ℝ) (Set.mem_univ _)
  simpa [Finset.centerMass, comparatorRegret, smul_eq_mul, ← mul_assoc] using hrun.2.2

theorem random_single_value : (∫ ω, observed ω ∂coin) = 1 / 2 := by
  norm_num [coin_integral, observed]

end Tests.OnlineToBatchCanary

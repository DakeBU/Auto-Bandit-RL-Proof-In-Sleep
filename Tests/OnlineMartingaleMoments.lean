import BanditRLProof.OnlineMartingaleMoments
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section
namespace Tests.OnlineMartingaleMomentsCanary

open BanditRL.OnlineDeviation

def flip : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure
instance flip_prob : IsProbabilityMeasure flip := by unfold flip; infer_instance

theorem singleton (b : Bool) : flip.real {b} = 1/2 := by
  rw [Measure.real, flip, PMF.toMeasure_apply_singleton _ b (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]
  norm_num

def visible : Filtration (Fin 2) (inferInstance : MeasurableSpace Bool) :=
  ⟨fun i => if i = 0 then ⊥ else inferInstance, by
    intro i j h
    dsimp only
    split_ifs with a b
    · exact le_rfl
    · exact bot_le
    · omega
    · exact le_rfl, by intro i; dsimp only; split <;> simp⟩

def value (t : Fin 2) (b : Bool) : ℝ := if t = 0 then 2 else if b then 3 else 1

theorem terminal_mean : (∫ b, value 1 b ∂flip) = 2 := by
  rw [flip, PMF.integral_eq_sum]
  norm_num [value, PMF.uniformOfFintype_apply, Fintype.sum_bool, ENNReal.toReal_inv]

theorem terminal_square (b : Bool) : (value 1 b - value 0 b)^2 = 1 := by
  cases b <;> norm_num [value]

theorem value_adapted : StronglyAdapted visible value := by
  intro i
  fin_cases i
  · exact stronglyMeasurable_const (b := (2 : ℝ))
  · change StronglyMeasurable (value 1)
    exact Measurable.of_discrete.stronglyMeasurable

theorem one_toss : Martingale value visible flip := by
  refine ⟨value_adapted, fun i j h => ?_⟩
  rcases h.eq_or_lt with rfl | h
  · rw [condExp_of_stronglyMeasurable (visible.le i) (value_adapted i) (Integrable.of_finite)]
  have a : i = 0 := by omega
  have b : j = 1 := by omega
  subst i j
  change flip[value 1 | ⊥] =ᵐ[flip] (fun _ => (2 : ℝ))
  rw [condExp_bot, terminal_mean]

theorem unit_differences (i : Fin 1) :
    ∀ᵐ ω ∂flip, |value i.succ ω - value i.castSucc ω| ≤ ((1 : ℝ≥0) : ℝ) := by
  refine Filter.Eventually.of_forall fun b => ?_
  fin_cases i
  cases b <;> norm_num [value, Fin.succ]

theorem endpoint_mgf : HasSubgaussianMGF (value 1 - value 0) 1 flip := by
  have h := prefix_mgf flip visible value one_toss 1 zero_lt_one unit_differences 1 le_rfl
  simpa using h

theorem random_initial :
    ∃ Z : Fin 2 → Bool → ℝ, Z 0 true ≠ Z 0 false ∧
      Martingale Z (Filtration.const (Fin 2) inferInstance le_rfl) flip ∧
      HasSubgaussianMGF (Z 1 - Z 0) 1 flip := by
  let F := Filtration.const (Fin 2) (inferInstance : MeasurableSpace Bool) le_rfl
  let Z : Fin 2 → Bool → ℝ := fun _ => value 1
  have hs : StronglyMeasurable (value 1) := Measurable.of_discrete.stronglyMeasurable
  have hm : Martingale Z F flip := by
    refine ⟨fun _ => hs, fun i j _ => ?_⟩
    change flip[value 1 | F i] =ᵐ[flip] value 1
    rw [condExp_of_stronglyMeasurable (F.le i) hs Integrable.of_finite]
  refine ⟨Z, by norm_num [Z, value], hm, ?_⟩
  have hd (i : Fin 1) : ∀ᵐ ω ∂flip, |Z i.succ ω - Z i.castSucc ω| ≤ ((1 : ℝ≥0) : ℝ) :=
    Filter.Eventually.of_forall fun _ => by simp [Z]
  have h := prefix_mgf flip F Z hm 1 zero_lt_one hd 1 le_rfl
  simpa using h

end Tests.OnlineMartingaleMomentsCanary

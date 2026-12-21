import BanditRLProof.RL.FiniteLS
import BanditRLProof.RL.EmpiricalDeviation
open BanditRLProof.DiscountedRL
open MeasureTheory
noncomputable section
open BanditRLProof.FiniteLS
namespace Tests.FiniteLSCanary

open scoped Classical
def feature : Bool → Unit := fun _ => ()
def response (ω : Bool) : ℝ := if ω then 1 else 0
def center : Unit → ℝ := fun _ => 1/2
def candidates : Finset (Unit → ℝ) := {0,center}

theorem fair_regression : regression fairBit feature response center 1 := by
  refine ⟨by norm_num,measurable_of_countable _,measurable_of_countable _,
    measurable_of_countable _,?_,fun _ => by norm_num [center],?_⟩
  · filter_upwards with ω
    cases ω <;> norm_num [response]
  · intro h _ _
    rw [integral_fintype Integrable.of_finite,Fintype.sum_bool,fair_mass,fair_mass]
    norm_num [feature,response,center]

theorem two_moments :
    risk fairBit feature center 0 = 1/4 ∧
    (∫ ω, excess feature response center 0 ω ^ 2 ∂fairBit) = 5/16 := by
  unfold risk
  constructor <;> rw [integral_fintype Integrable.of_finite,Fintype.sum_bool,fair_mass,fair_mass]
    <;> norm_num [feature,response,center,excess]

theorem tied_rows :
    sumLoss feature response (fun i : Fin 4 => decide (i.val = 0)) 0 =
      sumLoss feature response (fun i : Fin 4 => decide (i.val = 0)) center := by
  norm_num [sumLoss,Fin.sum_univ_succ,feature,response,center]

theorem exclude_zero :
    3/4 ≤ (samples fairBit 1000).real {D | ∀ f ∈ candidates,
      (∀ g ∈ candidates, sumLoss feature response D f ≤ sumLoss feature response D g) →
      risk fairBit feature center f < 1/4} := by
  haveI : IsProbabilityMeasure (samples fairBit 1000) := by unfold samples; infer_instance
  have hf : ∀ f ∈ candidates, Measurable f ∧ ∀ a, f a ∈ Set.Icc (0:ℝ) 1 := by
    intro f h
    refine ⟨measurable_of_countable _,?_⟩
    simp only [candidates,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> norm_num [center]
  have h := erm_bound fairBit feature response center 1 candidates 1000 (1/4)
    fair_regression (by simp [candidates]) hf (by decide) (by norm_num) (by norm_num)
  rw [show (3/4:ℝ) = 1-1/4 by norm_num]
  apply h.trans
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro D hd f hh he
  have hc : candidates.card = 2 := by
    have hz : (0 : Unit → ℝ) ≠ center := by
      intro eq
      have := congrFun eq ()
      norm_num [center] at this
    simp [candidates,hz]
  have hmin : sInf (risk fairBit feature center '' (candidates : Set (Unit → ℝ))) ≤ 0 := by
    refine csInf_le (candidates.finite_toSet.image _).bddBelow ⟨center,by simp [candidates],?_⟩
    simp [risk]
  have hl : Real.log 16 ≤ 4 := by
    rw [show (16:ℝ) = 2^4 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hu := hd f hh he
  rw [hc] at hu
  norm_num at hu
  linarith

end Tests.FiniteLSCanary

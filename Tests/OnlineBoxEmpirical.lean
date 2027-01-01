import BanditRLProof.OnlineBoxEmpirical
import Tests.OnlineBoxSample
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset Set Filter
open BanditRL.OnlineConvex BanditRL.OnlineSubgradientPolicy BanditRL.OnlineTraining
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace Tests.OnlineBoxEmpiricalCanary

open BanditRL.OnlineAdaGrad Tests.OnlineBoxSampleCanary

theorem cost_at (x : Line) (j : Fin 2) :
    cost x j = x () * (if j = 0 then 1 else -(1/2)) := by
  unfold cost
  erw [EuclideanSpace.inner_eq_star_dotProduct (Tests.OnlineBoxSampleCanary.slope j) x]
  simp [dotProduct,Tests.OnlineBoxSampleCanary.slope,pt]

theorem mean_value (x : Line) : empirical cost x = x () / 4 := by
  unfold empirical
  simp [Fin.sum_univ_two,cost_at]
  ring

theorem supports (j : Fin 2) : SourceProper (fun z => (cost z j : EReal)) ∧
    ∀ z : Line, (∀ i, z i ∈ Icc (l i) (r i)) →
      (SourceSubdifferential (fun w => (cost w j : EReal)) z).Nonempty := by
  refine ⟨affine_proper _ _,fun z _ => ?_⟩
  unfold cost
  rw [affine_subdifferential]
  exact singleton_nonempty _

theorem cost_measurable : Measurable (fun y : Line × Fin 2 => cost y.1 y.2) := by
  simp only [cost_at]
  have h : Measurable (fun j : Fin 2 => if j = 0 then (1:ℝ) else -(1/2)) :=
    Measurable.of_discrete
  exact (show Measurable (fun y : Line × Fin 2 => y.1 ()) by fun_prop).mul (h.comp measurable_snd)

theorem empty_cost (ω : Fin 0 → Fin 2) :
    boxTapeRegret l r 0 cost ω (pt (-1)) = 0 := by
  rw [box_tape_cost]
  simp

theorem one_sample_cost :
    boxTapeRegret l r 0 cost (fun _ : Fin 1 => 0) (pt (-1)) = 1 := by
  rw [box_tape_cost]
  norm_num [Finset.range_one,cost_at,pt,first_is_fixed]

theorem one_sample_gap (u : Line) : boxExpectedGap l r 0 cost 1 u = -(u () / 4) := by
  simp only [boxExpectedGap,unit_average,mean_value]
  simp

theorem conversion (T : ℕ) (h : 0 < T) :
    boxExpectedGap l r 0 cost T (pt (-1)) ≤
      (∫ ω : Fin T → Fin 2, boxTapeRegret l r 0 cost ω (pt (-1))
        ∂Measure.pi (fun _ : Fin T => (PMF.uniformOfFintype (Fin 2)).toMeasure)) / (T : ℝ) :=
  sample_box_conversion l r 0 zero_allowed cost supports cost_measurable h _
    (interval _ (by norm_num [Set.mem_Icc]))

def peek (j : Fin 2) : Line := pt (if j = 0 then -1 else 1)

theorem peek_in_box (j : Fin 2) (i : Unit) : peek j i ∈ Icc (l i) (r i) := by
  unfold peek
  apply interval
  split <;> norm_num [Set.mem_Icc]

theorem peek_population :
    (∫ j, empirical cost (peek j) ∂(PMF.uniformOfFintype (Fin 2)).toMeasure) -
      empirical cost (pt (-1)) = 1/4 := by
  rw [uniform_mean, Fin.sum_univ_two]
  norm_num [mean_value,peek,pt]

theorem peek_observed :
    (∫ j, cost (peek j) j - cost (pt (-1)) j
      ∂(PMF.uniformOfFintype (Fin 2)).toMeasure) = -(1/2) := by
  rw [uniform_mean, Fin.sum_univ_two]
  norm_num [cost_at,peek,pt]

theorem peek_breaks_conversion :
    (∫ j, cost (peek j) j - cost (pt (-1)) j
      ∂(PMF.uniformOfFintype (Fin 2)).toMeasure) <
      (∫ j, empirical cost (peek j) ∂(PMF.uniformOfFintype (Fin 2)).toMeasure) -
        empirical cost (pt (-1)) := by
  rw [peek_observed, peek_population]
  norm_num

end Tests.OnlineBoxEmpiricalCanary

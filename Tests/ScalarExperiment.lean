import BanditRLProof.RL.ScalarExperiment
import Tests.ScalarComparator
import Tests.ScalarRiskIntegral
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ProbabilityTheory
noncomputable section
namespace Tests.ScalarExperimentCanary

open BanditRLProof.RL.FixedPrior Tests.ScalarComparatorCanary Tests.ScalarRiskIntegralCanary

theorem singleton_experiment (π : Measure ℝ) [IsProbabilityMeasure π]
    (hp : ∀ᵐ m ∂π, |m| ≤ 1) :
    ∀ᶠ k : ℕ in atTop, 16 ≤ k ∧
      (∫ m, scalarRisk (Kernel.deterministic id measurable_id)
        1 1 1 ((k:ℝ)/10000) (fun _ => id) (k^2) m ∂π) <
        Real.sqrt ((k:ℝ)^2)/2500 := by
  obtain ⟨a,ha,l,hl,h,hh,_,finish⟩ := kernel_square_comparison (Ω := ℝ)
    {(1:ℝ)} (Set.singleton_nonempty _) isCompact_singleton π (by simpa using hp)
  simp only [Set.mem_singleton_iff] at ha hl hh
  subst a
  subst l
  subst h
  refine finish (fun _ => Kernel.deterministic id measurable_id) (fun _ => inferInstance)
    (fun _ _ => id) (fun _ _ => measurable_id) ?_
  intro k _
  filter_upwards [hp] with m hm
  intro i _
  simp only [Kernel.deterministic_apply,id_eq]
  refine ⟨?_,Real.measurableSpace,le_rfl,fun _ _ => measurable_id,?_⟩
  · simpa using hm
  · rw [condExp_of_stronglyMeasurable le_rfl stronglyMeasurable_id
      (integrable_dirac (by simp))]
    simp [scalarAction,Filter.EventuallyEq]

end Tests.ScalarExperimentCanary

import BanditRLProof.RL.ScalarRisk
import Tests.ScalarDrift
import Tests.ScalarExpectedCost
import Mathlib.Tactic

open MeasureTheory Filter Topology
noncomputable section
namespace Tests.ScalarRiskCanary

open BanditRLProof.RL.FixedPrior Tests.ScalarDriftCanary Tests.ScalarExpectedCostCanary

theorem zero_prior_example :
    ∀ᶠ k : ℕ in atTop, 16 ≤ k ∧
      (∫ _m, (0:ℝ) ∂(Measure.dirac (0:ℝ))) < Real.sqrt ((k:ℝ)^2)/2500 := by
  obtain ⟨a,ha,l,hl,h,hh,_,run⟩ :=
    scalar_prior_test (Ω := ℝ) ({(0:ℝ)} : Set ℝ) (Set.singleton_nonempty _)
      isCompact_singleton (Measure.dirac 0) (by simp)
  refine run (fun _ _ => 0) (fun _ => integrable_const _) ?_
  intro k _
  filter_upwards [ae_eq_dirac (a := (0:ℝ)) id] with m hm
  change m = 0 at hm
  subst m
  refine ⟨0,by simp,fun z _ => by simp,Measure.dirac 0,inferInstance,
    (fun _ _ => 0),fun _ => measurable_const,by simp,?_,?_⟩
  · intro i _ f _ _
    simp
  · simp [comparatorCost]

end Tests.ScalarRiskCanary

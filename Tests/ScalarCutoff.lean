import BanditRLProof.RL.ScalarCutoff
import Tests.ScalarTrial
import Tests.ScalarBudget
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ProbabilityTheory
noncomputable section
namespace Tests.ScalarCutoffCanary

open BanditRLProof.RL.FixedPrior Tests.ScalarTrialCanary Tests.ScalarBudgetCanary

theorem prior_uniform_zero (π : Measure ℝ) [IsProbabilityMeasure π] :
    ∀ᶠ k : ℕ in atTop, 16 ≤ k ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (K : Kernel ℝ Ω) [IsMarkovKernel K]
        (r : ℕ → Ω → ℝ), (∀ i, Measurable (r i)) →
        (∀ᵐ m ∂π, compatibleLaw K 0 0 0 ((k:ℝ)/10000) r (k^2) m) →
        (∫ m, scalarRisk K 0 0 0 ((k:ℝ)/10000) r (k^2) m ∂π) <
          Real.sqrt ((k:ℝ)^2)/2500 := by
  obtain ⟨a,ha,l,hl,h,hh,_,cut⟩ := prior_cutoff.{0}
    {(0:ℝ)} (Set.singleton_nonempty _) isCompact_singleton π (by simp)
  simp only [Set.mem_singleton_iff] at ha hl hh
  subst a
  subst l
  subst h
  exact cut

theorem fixed_zero_is_compatible (m : ℝ) (k : ℕ) :
    compatibleLaw (Kernel.deterministic id measurable_id)
      0 0 0 ((k:ℝ)/10000) (trialPay 0 0 0 ((k:ℝ)/10000)) (k^2) m :=
  trial_compatible {(0:ℝ)} _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp)

end Tests.ScalarCutoffCanary

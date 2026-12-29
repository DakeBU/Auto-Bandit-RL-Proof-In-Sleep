import BanditRLProof.RL.ScalarBudget

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 5, auxiliary analysis for Theorem 5.5, pp. 67–68.
Choose a threshold for the horizon index before specifying the compatible observation law or its sample space.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ProbabilityTheory
noncomputable section
namespace BanditRLProof.RL.FixedPrior

theorem prior_cutoff (D : Set ℝ) (hd : D.Nonempty) (hc : IsCompact D)
    (π : Measure ℝ) [IsProbabilityMeasure π]
    (valid : ∀ᵐ m ∂π, ∀ z ∈ D, |m*z| ≤ 1) :
    ∃ a ∈ D, ∃ l ∈ D, ∃ h ∈ D, (∀ y ∈ D, |y| ≤ |a| ∧ l ≤ y ∧ y ≤ h) ∧
      ∀ᶠ k : ℕ in atTop, 16 ≤ k ∧
        ∀ (Ω : Type*) [MeasurableSpace Ω] (K : Kernel ℝ Ω) [IsMarkovKernel K]
          (r : ℕ → Ω → ℝ), (∀ i, Measurable (r i)) →
          (∀ᵐ m ∂π, compatibleLaw K a l h ((k:ℝ)/10000) r (k^2) m) →
          (∫ m, scalarRisk K a l h ((k:ℝ)/10000) r (k^2) m ∂π) <
            Real.sqrt ((k:ℝ)^2)/2500 := by
  obtain ⟨a,ha,l,hl,h,hh,he⟩ := compact_actions D hd hc
  refine ⟨a,ha,l,hl,h,hh,he,?_⟩
  filter_upwards [budget_limit π a] with k hk
  refine ⟨hk.1,?_⟩
  intro Ω _ K _ r hr law
  apply lt_of_le_of_lt _ hk.2
  apply integral_mono_ae (scalar_risk_integrable K D _ _ _ _ ha hl hh π valid r hr (k^2))
    (budget_integrable π a k)
  filter_upwards [valid,law] with m hv hm
  exact risk_le_budget K D m a l h ha hl hh he hv k hk.1 r hr hm

end BanditRLProof.RL.FixedPrior

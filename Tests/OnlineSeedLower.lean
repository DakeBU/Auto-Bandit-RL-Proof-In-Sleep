import BanditRLProof.OnlineSeedLower
import Tests.OnlineSeedPolicy
import Tests.OnlineMeanRegret
import Mathlib.Tactic

open Finset MeasureTheory BanditRL.OnlineLinearization BanditRL.OnlineCombine
noncomputable section
namespace Tests.OnlineSeedLowerCanary

open BanditRL.OnlineLower Tests.OnlineSeedPolicyCanary Tests.OnlineMeanRegretCanary

theorem lower_fixed (μ : Measure Bool) [IsProbabilityMeasure μ] (n : ℕ) :
    ∃ g : ℕ → ℝ, (∀ t < n, ‖g t‖ = 1) ∧
      (∀ᵐ b ∂μ, ∀ t < n, linearRun (seeded b) g t ∈ interval.carrier) ∧
      ∃ y ∈ interval.carrier, Integrable (fun b => linearCost (seeded b) g y n) μ ∧
        Real.sqrt 2 * 1 * 3 * Real.sqrt (n:ℝ) / 4 ≤
          (∫ b, linearCost (seeded b) g y n ∂μ) := by
  rw [← diameter]
  exact remark_5_3 μ interval isCompact_Icc.isBounded (by rw [diameter]; norm_num)
    seeded (measurable_seed μ) (both_legal μ) 1 zero_le_one n

theorem two_oblivious_rounds (μ : Measure Bool) [IsProbabilityMeasure μ] :
    ∃ g : ℕ → ℝ, (∀ t < 2, ‖g t‖ = 1) ∧
      ∃ y ∈ interval.carrier, 3/2 ≤ (∫ b, linearCost (seeded b) g y 2 ∂μ) := by
  obtain ⟨g,hg,_,y,hy,_,he⟩ := lower_fixed μ 2
  refine ⟨g,hg,y,hy,?_⟩
  norm_num at he
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem zero_budget (μ : Measure Bool) [IsProbabilityMeasure μ] (n : ℕ) :
    ∃ g : ℕ → ℝ, (∀ t < n, ‖g t‖ = 0) ∧ ∃ y ∈ interval.carrier,
      0 ≤ (∫ b, linearCost (seeded b) g y n ∂μ) := by
  obtain ⟨g,hg,_,y,hy,_,he⟩ :=
    remark_5_3 μ interval isCompact_Icc.isBounded (by rw [diameter]; norm_num)
      seeded (measurable_seed μ) (both_legal μ) 0 le_rfl n
  exact ⟨g,hg,y,hy,by simpa using he⟩

end Tests.OnlineSeedLowerCanary

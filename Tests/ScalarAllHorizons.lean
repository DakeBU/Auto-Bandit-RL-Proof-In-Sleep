import BanditRLProof.RL.ScalarAllHorizons
import Tests.ScalarRootIndex
import Tests.ScalarScaledEnvelope
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ProbabilityTheory
noncomputable section
namespace Tests.ScalarAllHorizonsCanary

open BanditRLProof.RL.FixedPrior Tests.ScalarRootIndexCanary Tests.ScalarScaledEnvelopeCanary

theorem threshold_three : (1/2500:ℝ)/4 * (rootIndex 3:ℝ) = 1/10000 := by
  norm_num [round_three]

theorem prior_target (π : Measure ℝ) [IsProbabilityMeasure π] (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧
      (∫ m, (rootIndex n:ℝ)*scaledEnvelope a (1/2500) (rootIndex n) m ∂π) < Real.sqrt n/2500 := by
  filter_upwards [all_horizon_envelope π a (1/2500) (by norm_num)] with n hn
  exact ⟨hn.1,hn.2.trans_eq (by ring)⟩

theorem asymmetric :
    let b := (1:ℝ)/4 * (rootIndex 3:ℝ)
    scalarRisk (Kernel.deterministic id measurable_id) (-2) (-2) 1 b
      (trialPay (-2) (-2) 1 b) 3 (1/2) ≤
        (rootIndex 3:ℝ)*scaledEnvelope (-2) 1 (rootIndex 3) (1/2) := by
  have h : ∀ z ∈ Set.Icc (-2:ℝ) 1, |1/2*z| ≤ 1 := by
    intro z hz
    rw [abs_le]
    constructor <;> linarith [hz.1,hz.2]
  have he : ∀ y ∈ Set.Icc (-2:ℝ) 1, |y| ≤ |(-2:ℝ)| ∧ -2 ≤ y ∧ y ≤ 1 := by
    intro y hy
    refine ⟨?_,hy⟩
    rw [abs_le]
    norm_num
    constructor <;> linarith [hy.1,hy.2]
  apply all_horizon_risk _ (Set.Icc (-2:ℝ) 1) _ _ _ _ 1 (by norm_num) (by norm_num) (by norm_num)
    he h (by norm_num) 3 (by decide) _ (trial_pay_measurable _ _ _ _)
  exact trial_compatible (Set.Icc (-2:ℝ) 1) _ _ _ _ _ _ (by norm_num) (by norm_num)
    (by norm_num) h

theorem only_zero (π : Measure ℝ) [IsProbabilityMeasure π] (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (K : Kernel ℝ Ω) [IsMarkovKernel K]
        (r : ℕ → Ω → ℝ), (∀ i, Measurable (r i)) →
        (∀ᵐ m ∂π, compatibleLaw K 0 0 0 (δ/4 * (rootIndex n:ℝ)) r n m) →
        (∫ m, scalarRisk K 0 0 0 (δ/4 * (rootIndex n:ℝ)) r n m ∂π) < δ*Real.sqrt n := by
  obtain ⟨a,ha,l,hl,h,hh,_,cut⟩ := prior_all_horizons.{0}
    {(0:ℝ)} (Set.singleton_nonempty _) isCompact_singleton π (by simp)
  simp only [Set.mem_singleton_iff] at ha hl hh
  subst a
  subst l
  subst h
  exact cut δ hδ

end Tests.ScalarAllHorizonsCanary

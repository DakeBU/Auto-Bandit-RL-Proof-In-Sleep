import BanditRLProof.RL.ScalarPathCost

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 5, auxiliary analysis for Theorem 5.5, pp. 67–68.
Apply the conditional reward means at each round to bound the expected path comparison.
-/

open MeasureTheory Filter Topology
open scoped ProbabilityTheory
noncomputable section
namespace BanditRLProof.RL.FixedPrior

theorem history_cost {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m a l h y b : ℝ) (n : ℕ)
    (hl : l ≤ y) (hh : y ≤ h) (ha : |y| ≤ |a|)
    (hal : |l| ≤ |a|) (hah : |h| ≤ |a|) (hb : 0 < b) (hu : |m*a| ≤ 1)
    (r : ℕ → Ω → ℝ) (hr : ∀ i, Measurable (r i))
    (hz : ∀ i < n, ∀ᵐ ω ∂μ, |r i ω| ≤ 1)
    (past : ∀ i < n, ∃ G : MeasurableSpace Ω, G ≤ mΩ ∧
      (∀ t < i, Measurable[G] (r t)) ∧
      (μ[r i | G] =ᵐ[μ] fun ω => m*scalarAction a l h b (beforeSum b r i ω))) :
    (∫ ω, pathRegret m a l h b y r n ω ∂μ) ≤
      2*(b+1)+n*(2*|m*a| * Real.exp (-|m*a| * b)) := by
  rw [path_integral μ m a l h b y r hr n]
  apply scalar_expected_cost μ m a l h y b n hl hh ha hal hah hb hu r hr hz
  intro i hi
  obtain ⟨G,hG,hp,hc⟩ := past i hi
  refine history_test (mΩ := mΩ) μ hG m a l h b r i hp ?_ hc
  exact (integrable_const (1:ℝ)).mono' (hr i).aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hz i hi)

end BanditRLProof.RL.FixedPrior

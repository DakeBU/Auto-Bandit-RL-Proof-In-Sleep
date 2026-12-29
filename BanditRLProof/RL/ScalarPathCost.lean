import BanditRLProof.RL.ScalarPast

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 5, auxiliary analysis for Theorem 5.5, pp. 67–68.
Express a fixed action comparison as a sum of integrable mean differences along the observed path.
-/

open MeasureTheory Filter Topology
open scoped ProbabilityTheory
noncomputable section
namespace BanditRLProof.RL.FixedPrior

def pathRegret {Ω : Type*} (m a l h b y : ℝ) (r : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (n:ℝ)*(m*y) - ∑ i ∈ Finset.range n, m*scalarAction a l h b (beforeSum b r i ω)

theorem path_cost_sum {Ω : Type*} (m a l h b y : ℝ) (r : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    pathRegret m a l h b y r n ω =
      ∑ i ∈ Finset.range n, comparatorCost m a l h b y r i ω := by
  simp [pathRegret,comparatorCost,Finset.sum_sub_distrib]

theorem path_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m a l h b y : ℝ)
    (r : ℕ → Ω → ℝ) (hr : ∀ i, Measurable (r i)) (n : ℕ) :
    Integrable (pathRegret m a l h b y r n) μ := by
  rw [show pathRegret m a l h b y r n =
      fun ω => ∑ i ∈ Finset.range n, comparatorCost m a l h b y r i ω from
    funext (path_cost_sum m a l h b y r n)]
  exact integrable_finset_sum _ fun i _ => comparator_integrable μ m a l h b y r hr i

theorem path_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m a l h b y : ℝ)
    (r : ℕ → Ω → ℝ) (hr : ∀ i, Measurable (r i)) (n : ℕ) :
    (∫ ω, pathRegret m a l h b y r n ω ∂μ) =
      ∑ i ∈ Finset.range n, ∫ ω, comparatorCost m a l h b y r i ω ∂μ := by
  simp_rw [path_cost_sum]
  exact integral_finset_sum _ fun i _ => comparator_integrable μ m a l h b y r hr i

end BanditRLProof.RL.FixedPrior

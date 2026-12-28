import BanditRLProof.RL.ScalarComparator

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 5, auxiliary analysis for Theorem 5.5, pp. 67–68.
Build a measurable function of the parameter by averaging the path cost against a kernel. Bound it using the legality of every action mean.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ProbabilityTheory
noncomputable section
namespace BanditRLProof.RL.FixedPrior

def scalarRisk {Ω : Type*} [MeasurableSpace Ω] (K : Kernel ℝ Ω)
    (a l h b : ℝ) (r : ℕ → Ω → ℝ) (n : ℕ) (m : ℝ) : ℝ :=
  ∫ ω, pathRegret m a l h b (bestEnd l h m) r n ω ∂(K m)

theorem joint_path_measurable {Ω : Type*} [MeasurableSpace Ω]
    (a l h b : ℝ) (r : ℕ → Ω → ℝ) (hr : ∀ i, Measurable (r i)) (n : ℕ) :
    Measurable (fun p : ℝ × Ω => pathRegret p.1 a l h b (bestEnd l h p.1) r n p.2) := by
  have hJ (i : ℕ) : Measurable fun ω => scalarAction a l h b (beforeSum b r i ω) :=
    action_past _ a l h b r i (fun t _ => hr t)
  exact (measurable_const.mul (measurable_fst.mul
    ((best_end_measurable l h).comp measurable_fst))).sub
    (Finset.measurable_sum _ (fun i _ => measurable_fst.mul ((hJ i).comp measurable_snd)))

theorem scalar_risk_measurable {Ω : Type*} [MeasurableSpace Ω] (K : Kernel ℝ Ω)
    [IsMarkovKernel K]
    (a l h b : ℝ) (r : ℕ → Ω → ℝ) (hr : ∀ i, Measurable (r i)) (n : ℕ) :
    Measurable (scalarRisk K a l h b r n) := by
  exact ((joint_path_measurable a l h b r hr n).stronglyMeasurable.integral_kernel_prod_right'
    (κ := K)).measurable

theorem path_cap {Ω : Type*} (D : Set ℝ) (m a l h b y : ℝ)
    (ha : a ∈ D) (hl : l ∈ D) (hh : h ∈ D) (hy : y ∈ D)
    (valid : ∀ z ∈ D, |m*z| ≤ 1) (r : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    |pathRegret m a l h b y r n ω| ≤ 2*n := by
  rw [path_cost_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i ∈ Finset.range n, (2:ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      unfold comparatorCost
      have hz := valid _ (admissible_choice D a l h b (beforeSum b r i ω) ha hl hh)
      exact (abs_sub _ _).trans (by linarith [valid y hy])
    _ = _ := by simp [mul_comm]

theorem scalar_risk_cap {Ω : Type*} [MeasurableSpace Ω] (K : Kernel ℝ Ω)
    [IsMarkovKernel K]
    (D : Set ℝ) (m a l h b : ℝ) (ha : a ∈ D) (hl : l ∈ D) (hh : h ∈ D)
    (valid : ∀ z ∈ D, |m*z| ≤ 1) (r : ℕ → Ω → ℝ)
    (hr : ∀ i, Measurable (r i)) (n : ℕ) :
    Integrable (pathRegret m a l h b (bestEnd l h m) r n) (K m) ∧
      |scalarRisk K a l h b r n m| ≤ 2*n := by
  have hy : bestEnd l h m ∈ D := by
    unfold bestEnd
    split_ifs <;> assumption
  refine ⟨path_integrable (K m) m a l h b _ r hr n,?_⟩
  have bound : ∀ᵐ ω ∂(K m), ‖pathRegret m a l h b (bestEnd l h m) r n ω‖ ≤ 2*n :=
    Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact path_cap D m a l h b _ ha hl hh hy valid r n ω
  simpa only [scalarRisk,Real.norm_eq_abs,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const bound

theorem scalar_risk_integrable {Ω : Type*} [MeasurableSpace Ω] (K : Kernel ℝ Ω)
    [IsMarkovKernel K]
    (D : Set ℝ) (a l h b : ℝ) (ha : a ∈ D) (hl : l ∈ D) (hh : h ∈ D)
    (π : Measure ℝ) [IsProbabilityMeasure π]
    (valid : ∀ᵐ m ∂π, ∀ z ∈ D, |m*z| ≤ 1)
    (r : ℕ → Ω → ℝ) (hr : ∀ i, Measurable (r i)) (n : ℕ) :
    Integrable (scalarRisk K a l h b r n) π := by
  refine (integrable_const (2*(n:ℝ))).mono'
    (scalar_risk_measurable K a l h b r hr n).aestronglyMeasurable ?_
  filter_upwards [valid] with m hm
  rw [Real.norm_eq_abs]
  exact (scalar_risk_cap K D m a l h b ha hl hh hm r hr n).2

end BanditRLProof.RL.FixedPrior

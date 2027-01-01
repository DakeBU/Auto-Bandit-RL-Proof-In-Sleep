import BanditRLProof.RL.FittedGuarantee
open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL
open BanditRLProof.DiscountedRL.FittedControl
open BanditRLProof.FixedRegression (Batch)
noncomputable section
open BanditRLProof.DiscountedRL.FittedGuarantee
namespace Tests.FittedGuaranteeCanary

open scoped Classical
def move : Kernel (Unit × Unit) Unit := Kernel.deterministic Prod.fst measurable_fst

theorem same_rows (n : ℕ) (D : Fin n → (Unit × Unit) × Unit) :
    empirical (1/2) (logged (fun _ => 1) D) 0 0 = n := by
  simp [empirical,logged,label,maxValue]

theorem confidence :
    (0:ℝ) < 1/4/2 ∧ 1/4/2 < (1:ℝ) ∧
      Real.log (2 * (2:ℝ) / (1/4/2)) = Real.log (2 * (2:ℝ)^2 / (1/4)) := by
  simpa using allocate (N := 2) (δ := 1/4) (by decide) (by norm_num) (by norm_num)

theorem long_run :
    Real.log (2 * (2:ℝ)^2 / (1/4)) < Real.log (2 * (2:ℝ)^2 * 1000 / (1/4)) := by
  exact Real.log_lt_log (by norm_num) (by norm_num)

instance move_markov : IsMarkovKernel move := by unfold move; infer_instance

theorem one_event :
    ∃ G : Set (Fin 100 → (Unit × Unit) × Unit), MeasurableSet G ∧
      3/4 ≤ (dataset move (Measure.dirac ((),())) 100).real G ∧
      ∀ D ∈ G, ∀ q, fits (1/2) {0} (logged 0 D) q → ∀ K : ℕ, 0 < K → ∀ t < K,
      error move 0 (1/2) (Measure.dirac ((),())) (q t) (q (t+1)) ≤
        20 * ((1-1/2)⁻¹)^2 * Real.log (2 * K / (1/4)) / 100 +
          3 * inherent move 0 (1/2) (Measure.dirac ((),())) {0} := by
  have h := fitted_bound move 0 (1/2) (Measure.dirac ((),())) {0} 100 (1/4)
    (by norm_num) (by norm_num) (by simp) (Finset.singleton_nonempty _)
    (by simp; norm_num) (by decide) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

end Tests.FittedGuaranteeCanary

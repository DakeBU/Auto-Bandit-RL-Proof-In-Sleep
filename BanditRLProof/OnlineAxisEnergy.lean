import BanditRLProof.OnlineAdaptiveOSD
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Section 4.2.4, pp. 40, 46–47.
Swap the two square sums, prove the weighted estimate, and recover both inequalities in Equation (4.5) for one common finite table.
-/

open Set Finset
noncomputable section
namespace BanditRL.OnlineAdaGrad

def axisSize {ι : Type*} [Fintype ι] (g : ℕ → EuclideanSpace ℝ ι) (T : ℕ) (i : ι) : ℝ :=
  Real.sqrt (∑ t ∈ range T, (g t i)^2)

theorem axis_squares {ι : Type*} [Fintype ι] (g : ℕ → EuclideanSpace ℝ ι) (T : ℕ) :
    ∑ i, (axisSize g T i)^2 = ∑ t ∈ range T, ‖g t‖^2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [Finset.sum_comm (s := range T)]
  apply Finset.sum_congr rfl
  intro i _
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem axis_sum_dominates {ι : Type*} [Fintype ι] (g : ℕ → EuclideanSpace ℝ ι) (T : ℕ) :
    Real.sqrt (∑ t ∈ range T, ‖g t‖^2) ≤ ∑ i, axisSize g T i := by
  rw [← axis_squares]
  exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _,
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => Real.sqrt_nonneg _⟩

theorem axis_weights {ι : Type*} [Fintype ι] (w : ι → ℝ) (g : ℕ → EuclideanSpace ℝ ι) (T : ℕ) :
    ∑ i, w i * axisSize g T i ≤
      Real.sqrt (∑ i, (w i)^2) * Real.sqrt (∑ t ∈ range T, ‖g t‖^2) := by
  rw [← axis_squares]
  exact Real.sum_mul_le_sqrt_mul_sqrt univ w (axisSize g T)

theorem source_equation4_5 {ι : Type*} [Fintype ι] (g : ℕ → EuclideanSpace ℝ ι) (T : ℕ) :
    Real.sqrt (∑ t ∈ range T, ‖g t‖^2) ≤ ∑ i, axisSize g T i ∧
    ∑ i, axisSize g T i ≤ Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt (∑ t ∈ range T, ‖g t‖^2) := by
  refine ⟨axis_sum_dominates g T, ?_⟩
  simpa using axis_weights (fun _ => 1) g T

end BanditRL.OnlineAdaGrad

import BanditRLProof.OnlineCombine
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.7, p. 56.
Compute regret relative to zero and identify which observations can affect it.
-/

open Finset BanditRL.OnlineLearning BanditRL.OnlineLinearization BanditRL.OnlineCombine
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace BanditRL.OnlineOrigin

theorem null_cost (A : LinearPolicy (E := E)) (g : ℕ → E) (t : ℕ) :
    linearCost A g 0 t = ∑ i ∈ range t, inner ℝ (g i) (linearRun A g i) := by
  simp [linearCost, comparatorRegret, linearLoss]

theorem signed_regret (A : LinearPolicy (E := E)) (g : ℕ → E) (u : E) (t : ℕ) :
    linearCost A g u t = linearCost A g 0 t - inner ℝ (∑ i ∈ range t, g i) u := by
  rw [null_cost, sum_inner]
  rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem strict_run (A : LinearPolicy (E := E)) (g z : ℕ → E) (t : ℕ) (h : ∀ i < t, g i = z i) :
    linearRun A g t = linearRun A z t := by
  unfold linearRun
  congr 1
  funext i
  exact h i.val i.isLt

theorem strict_cost (A : LinearPolicy (E := E)) (g z : ℕ → E) (t : ℕ) (h : ∀ i < t, g i = z i) :
    linearCost A g 0 t = linearCost A z 0 t := by
  rw [null_cost, null_cost]
  apply sum_congr rfl
  intro i hi
  have hit := mem_range.mp hi
  rw [h i hit, strict_run A g z i (fun j hj => h j (lt_trans hj hit))]

end BanditRL.OnlineOrigin

import BanditRLProof.OnlineDualEndpoints
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Exercise 5.1, p. 59. See Theorem 5.1, pp. 50–51.
Feed past linear losses to an unrestricted deterministic strategy for online convex optimization.
-/

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine BanditRL.OnlineLearning
open scoped NNReal
noncomputable section
namespace BanditRL.OnlineLower

def lossToDual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : (t : ℕ) → (Fin t → (E → ℝ)) → E) (t : ℕ) (p : Fin t → (E →L[ℝ] ℝ)) : E :=
  B t (fun i x => p i x)

theorem dual_convex_loss {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E →L[ℝ] ℝ) :
    ConvexOn ℝ Set.univ (fun x => φ x) := by
  exact φ.toLinearMap.convexOn convex_univ

theorem dual_lipschitz_loss {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E →L[ℝ] ℝ) (L : ℝ≥0) (hφ : ‖φ‖ ≤ (L : ℝ)) :
    LipschitzWith L (fun x => φ x) := by
  exact ContinuousLinearMap.lipschitzWith_of_opNorm_le hφ

theorem loss_to_dual_play {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : (t : ℕ) → (Fin t → (E → ℝ)) → E) (g : ℕ → E →L[ℝ] ℝ) (t : ℕ) :
    dualPlay (lossToDual B) g t = B t (fun i x => g i.val x) := by
  rfl

end BanditRL.OnlineLower

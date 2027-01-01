import BanditRLProof.OnlineExactBounds
import BanditRLProof.OnlineGuessingPath
import BanditRLProof.OnlineLearningFTLState

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 120, Example 7.26, using the game on pp. 1 and 3 and the bound on p. 119.
Connect the scalar square loss to the dual support and curvature conditions of Corollary 7.25.
-/

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineGradientDescent (unitInterval)

noncomputable section

namespace BanditRL.OnlineLearning.Leader

def guessDual (y : ℕ → ℝ) (i : ℕ) (p : ℝ) : ℝ →L[ℝ] ℝ :=
  InnerProductSpace.toDual ℝ ℝ (2 * (p-y i))

theorem guess_support (y : ℕ → ℝ) (i : ℕ) (p z : ℝ) :
    squareStream y i p + (guessDual y i p (z-p) : EReal) ≤ squareStream y i z := by
  have he := square_support y i p z
  simpa only [guessDual,InnerProductSpace.toDual_apply_apply] using he

theorem guess_norm (y : ℕ → ℝ) (i : ℕ) (p : ℝ) :
    ‖guessDual y i p‖ = 2 * |p-y i| := by
  rw [guessDual,(InnerProductSpace.toDual ℝ ℝ).norm_map,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]

theorem guess_dual_bound (y : ℕ → ℝ) (i : ℕ) {p : ℝ}
    (hp : p ∈ (Icc (0:ℝ) 1)) (hy : y i ∈ (Icc (0:ℝ) 1)) :
    ‖guessDual y i p‖ ≤ 2 := by
  have h := BanditRL.OnlineGradientDescent.gradient_square_bound (y i) p hy hp
  rw [BanditRL.OnlineGradientDescent.gradient_square,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  rw [guess_norm]
  exact h

theorem guess_losses (y : ℕ → ℝ) (T : ℕ) :
    curvedLosses (Icc (0:ℝ) 1) (squareStream y) (fun _ => 2) T := by
  intro i _
  refine ⟨(curvature_ambient_iff _ _ _).mpr ?_,?_,fun p _ =>
    ⟨guessDual y i p,guess_support y i p⟩⟩
  · exact ⟨(square_available y i).1,by norm_num,fun _ _ => EReal.coe_lt_top _,square_modulus y i⟩
  · intro r
    simp only [squareStream,EReal.coe_le_coe_iff]
    exact isClosed_le ((continuous_id.sub continuous_const).pow 2) continuous_const

end BanditRL.OnlineLearning.Leader

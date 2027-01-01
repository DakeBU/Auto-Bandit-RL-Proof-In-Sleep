import BanditRLProof.OnlineCurvedDomain
import BanditRLProof.OnlineGuessingOGD
import BanditRLProof.OnlineSquareMinimum
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Example 4.11 and the strategy of Theorem 1.3, pp. 1, 3–4 and 37–38.
Example 4.11. Embed the square loss in extended reals and select the gradient of the observed finite loss after prediction. Show that this choice is a global support and the modulus is two.
-/

open Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineLearning
open BanditRL.OnlineGradientDescent (unitInterval)
noncomputable section
namespace BanditRL.OnlineSubgradientPolicy

def squareStream (y : ℕ → ℝ) (t : ℕ) (x : ℝ) : EReal :=
  (((x-y t)^2 : ℝ) : EReal)

def observedSlope : SupportPolicy (E := ℝ) :=
  fun t _ h f => gradient (fun x => (f x).toReal) (h (Fin.last t))

theorem square_support (y : ℕ → ℝ) (t : ℕ) (x : ℝ) :
    2 * (x-y t) ∈ SourceSubdifferential (squareStream y t) x := by
  intro z
  have he (g v : ℝ) : inner ℝ g v = g*v := RCLike.inner_apply' _ _
  simp only [squareStream,← EReal.coe_add,EReal.coe_le_coe_iff,he]
  nlinarith [sq_nonneg (x-z)]

theorem square_available (y : ℕ → ℝ) (t : ℕ) :
    BanditRL.OnlineSubgradientDescent.SubdifferentiableOn unitInterval (squareStream y t) := by
  exact ⟨⟨fun _ => EReal.coe_ne_bot _,0,_,rfl⟩,fun x _ => ⟨_,square_support y t x⟩⟩

theorem square_modulus (y : ℕ → ℝ) (t : ℕ) :
    curvature (squareStream y t) unitInterval.carrier 2 := by
  refine ⟨unitInterval.convex,?_⟩
  intro x hx z hz a ha hb
  simp only [squareStream,smul_eq_mul,Real.norm_eq_abs,sq_abs,← EReal.coe_mul,
    ← EReal.coe_add,← EReal.coe_sub,EReal.coe_le_coe_iff]
  exact le_of_eq (by ring)

theorem observed_square (η : ℕ → ℝ) (y : ℕ → ℝ) (x₁ : ℝ) (t : ℕ) :
    selected unitInterval η (squareStream y) x₁ observedSlope t =
      2 * (output unitInterval η (squareStream y) x₁ observedSlope t - y t) := by
  change gradient (fun x => (squareStream y t x).toReal)
    (output unitInterval η (squareStream y) x₁ observedSlope t) = _
  simp only [squareStream,EReal.toReal_coe,BanditRL.OnlineGradientDescent.gradient_square]

theorem square_feedback (η : ℕ → ℝ) (y : ℕ → ℝ) (x₁ : ℝ) (T : ℕ) :
    LegalFeedback unitInterval η (squareStream y) x₁ observedSlope T := by
  intro t _
  rw [observed_square]
  exact square_support y t _

end BanditRL.OnlineSubgradientPolicy

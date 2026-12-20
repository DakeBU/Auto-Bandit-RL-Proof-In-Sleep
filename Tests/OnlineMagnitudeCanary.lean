import BanditRLProof
import Mathlib.Tactic.NormNum


open BanditRL.OnlineLearning BanditRL.OnlineMagnitudeDirection
noncomputable section
namespace DirectionChecks

def D : Direction ℝ := fun _ _ => ⟨1, by norm_num⟩
def Z : Magnitude := fun _ _ => -2
def g (_ : ℕ) : ℝ →L[ℝ] ℝ := (-3 : ℝ) • ContinuousLinearMap.id ℝ ℝ
def loss (_ : ℕ) (x : ℝ) := -3*x + (x+2)^2

theorem support (t : ℕ) (_ : t < 1) (v : ℝ) :
    loss t (play D Z g t) + g t (v - play D Z g t) ≤ loss t v := by
  simp [loss, play, D, Z, direction, scale, g]
  nlinarith [sq_nonneg (v+2)]

example : comparatorRegret loss (play D Z g) (-4) 1 = -10 ∧
    comparatorRegret (scalarLoss D g) (scale D Z g) 4 1 = 18 ∧
    comparatorRegret (directionLoss g) (direction D g) (-1) 1 = -6 := by
  norm_num [comparatorRegret, loss, play, D, Z, direction, scale, BanditRL.OnlineMagnitudeDirection.slope, scalarLoss, directionLoss, g]

example : comparatorRegret loss (play D Z g) (-4) 1 ≤ -6 := by
  obtain ⟨hl,hs,_⟩ := split_regret D Z g loss 1 support
  refine (hl (-4)).trans ?_
  rw [(hs (-4) (by norm_num)).2]
  norm_num [comparatorRegret, D, Z, direction, scale, BanditRL.OnlineMagnitudeDirection.slope, scalarLoss, directionLoss, g]

example : comparatorRegret loss (play D Z g) 0 1 ≤ 6 := by
  refine (split_regret D Z g loss 1 support).2.2.trans ?_
  norm_num [comparatorRegret, D, Z, direction, scale, BanditRL.OnlineMagnitudeDirection.slope, scalarLoss, g]

example : |BanditRL.OnlineMagnitudeDirection.slope D g 0| ≤ ‖g 0‖ := slope_bound D g 0

example : comparatorRegret loss (play D Z g) 0 0 ≤ 0 := by
  exact (split_regret D Z g loss 0 (by intro t ht; omega)).2.2.trans (by simp [comparatorRegret])

end DirectionChecks

namespace DirectionChecks

example (t : ℕ) : feedback D Z (fun n _ => g n) t = g t :=
  feedback_eq D Z (fun n _ => g n) t

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Direction E) (M : Magnitude) (L : ℕ → E → ℝ)
    (hs : ∀ t x, ∃ f : E →L[ℝ] ℝ, ∀ v, L t x + f (v - x) ≤ L t v) :
    ∃ G : ℕ → (E →L[ℝ] ℝ), ∀ T,
      comparatorRegret L (play B M G) 0 T ≤
        comparatorRegret (scalarLoss B G) (scale B M G) 0 T := by
  obtain ⟨G,hG⟩ := feedback_exists B M L hs
  exact ⟨G, fun T => (split_regret B M G L T (fun t _ => hG t)).2.2⟩

end DirectionChecks

namespace DirectionChecks

theorem all_finite_conclusions {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Direction E) (M : Magnitude) (L : ℕ → E → ℝ) (T : ℕ)
    (hs : ∀ t < T, ∀ x, ∃ f : E →L[ℝ] ℝ, ∀ v, L t x + f (v - x) ≤ L t v) :
    let G := runFeedback B M L
    (∀ u : E, u ≠ 0 → comparatorRegret L (play B M G) u T ≤
      comparatorRegret (scalarLoss B G) (scale B M G) ‖u‖ T +
        ‖u‖ * comparatorRegret (directionLoss G) (direction B G) (‖u‖⁻¹ • u) T) ∧
    comparatorRegret L (play B M G) 0 T ≤ comparatorRegret (scalarLoss B G) (scale B M G) 0 T := by
  obtain ⟨hl,hsplit,hzero⟩ := split_regret B M _ L T (finite_supports B M L T hs)
  exact ⟨fun u hu => (hl u).trans_eq (hsplit u hu).2, hzero⟩

example (L L' : ℕ → ℝ → ℝ) :
    play D Z (runFeedback D Z L) 0 = play D Z (runFeedback D Z L') 0 :=
  play_past_losses D Z L L' 0 (by intro i hi; omega)

end DirectionChecks

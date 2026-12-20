import BanditRLProof.OnlineMagnitudeFeedback

/-! Choose after seeing the current loss. Outside valid rounds the default zero functional has no support guarantee. -/

noncomputable section
namespace BanditRL.OnlineMagnitudeDirection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
def currentSupport (l : E → ℝ) (x : E) : E →L[ℝ] ℝ :=
  if h : ∃ f : E →L[ℝ] ℝ, ∀ v, l x + f (v - x) ≤ l v then Classical.choose h else 0

variable (D : Direction E) (Z : Magnitude) (loss : ℕ → E → ℝ)

def runFeedback : ℕ → (E →L[ℝ] ℝ) :=
  feedback D Z (fun t => currentSupport (loss t))

theorem run_step (t : ℕ) :
    runFeedback D Z loss t = currentSupport (loss t) (play D Z (runFeedback D Z loss) t) :=
  feedback_eq D Z (fun i => currentSupport (loss i)) t

theorem play_past_losses (other : ℕ → E → ℝ) (t : ℕ) (h : ∀ i < t, loss i = other i) :
    play D Z (runFeedback D Z loss) t = play D Z (runFeedback D Z other) t := by
  apply play_prefix
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have he := play_prefix D Z (runFeedback D Z loss) (runFeedback D Z other) i
      (fun j hj => ih j hj (lt_trans hj hi))
    rw [run_step D Z loss, run_step D Z other, he, h i hi]

theorem finite_supports (T : ℕ)
    (hs : ∀ t < T, ∀ x, ∃ f : E →L[ℝ] ℝ, ∀ v, loss t x + f (v - x) ≤ loss t v) :
    ∀ t < T, ∀ v, loss t (play D Z (runFeedback D Z loss) t) +
      runFeedback D Z loss t (v - play D Z (runFeedback D Z loss) t) ≤ loss t v := by
  intro t ht v
  rw [run_step D Z loss t]
  unfold currentSupport
  rw [dif_pos (hs t ht _)]
  exact Classical.choose_spec (hs t ht _) v

end BanditRL.OnlineMagnitudeDirection

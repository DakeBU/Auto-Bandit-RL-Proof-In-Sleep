import BanditRLProof.OnlineMagnitudeDirection

/-! Construct a stream from a play-dependent selector. An arbitrary selector need not give valid supports. -/

noncomputable section
namespace BanditRL.OnlineMagnitudeDirection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (D : Direction E) (Z : Magnitude)

/-- A time-indexed feedback oracle sees the current play. -/
def feedback (select : ℕ → E → (E →L[ℝ] ℝ)) : ℕ → (E →L[ℝ] ℝ) :=
  Nat.lt_wfRel.wf.fix (C := fun _ => E →L[ℝ] ℝ) fun t prev =>
    select t (play D Z (fun i => if h : i < t then prev i h else 0) t)

theorem feedback_eq (select : ℕ → E → (E →L[ℝ] ℝ)) (t : ℕ) :
    feedback D Z select t = select t (play D Z (feedback D Z select) t) := by
  conv => lhs; unfold feedback; rw [WellFounded.fix_eq]
  apply congrArg (select t)
  exact play_prefix D Z _ _ t (fun i h => dif_pos h)

theorem feedback_exists (loss : ℕ → E → ℝ)
    (hs : ∀ t x, ∃ f : E →L[ℝ] ℝ, ∀ v, loss t x + f (v - x) ≤ loss t v) :
    ∃ g : ℕ → (E →L[ℝ] ℝ), ∀ t v,
      loss t (play D Z g t) + g t (v - play D Z g t) ≤ loss t v := by
  let select : ℕ → E → (E →L[ℝ] ℝ) := fun t x => Classical.choose (hs t x)
  refine ⟨feedback D Z select, ?_⟩
  intro t v
  rw [feedback_eq D Z select t]
  exact Classical.choose_spec (hs t _) v

end BanditRL.OnlineMagnitudeDirection

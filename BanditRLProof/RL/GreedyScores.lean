import BanditRLProof.RL.StageDates

/-!
Agarwal et al., June 27, 2026. Chapter 8, p. 96. A consistent measurable selector is
optimal when the action scores agree with the true optimal scores.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- A fixed measurable policy attaining the maximum of each measurable stage score. -/
def consistent {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (H : ℕ) (q : ℕ → S × A → ℝ) (π : ℕ → S → A) : Prop :=
  (∀ h, Measurable (π h)) ∧
  ∀ h < H, Measurable (q h) ∧ ∀ s a, q h (s,a) ≤ q h (s,π h s)

/-- The maximal score before the horizon and zero at and after the terminal date. -/
def predicted {S A : Type*} (H : ℕ) (q : ℕ → S × A → ℝ) (h : ℕ) : S → ℝ :=
  if h < H then envelope (q h) else fun _ => 0

/-- Exact equality of the stage scores with the optimal action values before the horizon. -/
def realizes {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (H : ℕ) (q : ℕ → S × A → ℝ) : Prop :=
  ∀ h < H, q h = atStage M H h

theorem predicted_greedy {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] {H : ℕ} {q : ℕ → S × A → ℝ} {π : ℕ → S → A}
    (hc : consistent H q π) (h : ℕ) (hh : h < H) (s : S) :
    predicted H q h s = q h (s,π h s) := by
  rw [predicted,if_pos hh,envelope]
  exact ciSup_eq_of_forall_le_of_forall_lt_exists_gt ((hc.2 h hh).2 s)
    (fun _ hlt => ⟨π h s,hlt⟩)

theorem predicted_measurable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] {H : ℕ} {q : ℕ → S × A → ℝ} {π : ℕ → S → A}
    (hc : consistent H q π) (h : ℕ) : Measurable (predicted H q h) := by
  by_cases hh : h < H
  · rw [show predicted H q h = fun s => q h (s,π h s) from funext (predicted_greedy hc h hh)]
    exact (hc.2 h hh).1.comp (measurable_id.prodMk (hc.1 h))
  · rw [predicted,if_neg hh]
    exact measurable_const

theorem realized_greedy :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : Model S A) (H : ℕ), 0 < H →
    ∀ (q : ℕ → S × A → ℝ) (π : ℕ → S → A) (hc : consistent H q π),
    realizes M H q →
    (∀ h ≤ H, predicted H q h = envelope (atStage M H h)) ∧
    achieves M H π hc.1 := by
  intro S A _ _ _ M H hH q π hc he
  have eq (h : ℕ) (hh : h ≤ H) : predicted H q h = envelope (atStage M H h) := by
    rcases eq_or_lt_of_le hh with rfl|hl
    · funext s
      simp [predicted,atStage,bell,envelope]
    · rw [predicted,if_pos hl,he h hl]
  refine ⟨eq,greedy_dates M H hH ?_ π hc.1 ?_⟩
  · intro h hh
    rw [← eq h hh]
    exact predicted_measurable hc h
  · intro h hh s a
    rw [← he h hh]
    exact (hc.2 h hh).2 s a

end BanditRLProof.RL.BellmanRank

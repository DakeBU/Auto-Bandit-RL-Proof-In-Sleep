import BanditRLProof.RL.HistoryActions

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
A tape of independent draws fixes past decisions under later updates.
-/

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace BanditRLProof.RL.AngularLower

theorem past_measurable {α : Type*} [MeasurableSpace α] (x₀ : α)
    (f : List Bool → (ℕ → α) → I → α) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (n : ℕ) (h : List Bool) :
    Measurable (fun ω : Fin (n+1) → I => pastActions x₀ f ω h) := by
  induction h with
  | nil =>
    simp only [pastActions]
    exact measurable_const
  | cons b h ih =>
    simp only [past_step]
    have he : Measurable (fun ω : Fin (n+1) → I => tapedAction x₀ f ω h) :=
      (hf h).comp (ih.prodMk (measurable_pi_apply (tapeSlot n h)))
    exact action_cons_measurable.comp (he.prodMk ih)

theorem taped_measurable {α : Type*} [MeasurableSpace α] (x₀ : α)
    (f : List Bool → (ℕ → α) → I → α) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (n : ℕ) (h : List Bool) :
    Measurable (fun ω : Fin (n+1) → I => tapedAction x₀ f ω h) := by
  exact (hf h).comp ((past_measurable x₀ f hf n h).prodMk
    (measurable_pi_apply (tapeSlot n h)))

theorem past_update {α : Type*} (x₀ : α)
    (f : List Bool → (ℕ → α) → I → α) {n : ℕ} (ω : Fin (n+1) → I)
    (h : List Bool) (i : Fin (n+1)) (hi : h.length ≤ i.val) (z : I) :
    pastActions x₀ f (Function.update ω i z) h = pastActions x₀ f ω h := by
  induction h with
  | nil => rfl
  | cons b h ih =>
    rw [List.length_cons] at hi
    have hlt : (tapeSlot n h) ≠ i := by
      intro e
      have he := congrArg Fin.val e
      rw [tape_slot_before n h (by omega)] at he
      omega
    rw [past_step,past_step,tapedAction,tapedAction,ih (by omega),
      Function.update_of_ne hlt]

theorem taped_update_later {α : Type*} (x₀ : α)
    (f : List Bool → (ℕ → α) → I → α) {n : ℕ} (ω : Fin (n+1) → I)
    (h : List Bool) (i : Fin (n+1)) (hi : h.length < i.val) (z : I) :
    tapedAction x₀ f (Function.update ω i z) h = tapedAction x₀ f ω h := by
  have hlt : tapeSlot n h ≠ i := by
    intro e
    have he := congrArg Fin.val e
    rw [tape_slot_before n h (by omega)] at he
    omega
  rw [tapedAction,tapedAction,past_update x₀ f ω h i hi.le,Function.update_of_ne hlt]

theorem taped_update_now {α : Type*} (x₀ : α)
    (f : List Bool → (ℕ → α) → I → α) {n : ℕ} (ω : Fin (n+1) → I)
    (h : List Bool) (hl : h.length ≤ n) (z : I) :
    tapedAction x₀ f (Function.update ω (tapeSlot n h) z) h =
      f h (pastActions x₀ f ω h) z := by
  have e : h.length ≤ (tapeSlot n h).val := (tape_slot_before n h hl).ge
  rw [tapedAction,past_update x₀ f ω h _ e,Function.update_self]

end BanditRLProof.RL.AngularLower

import BanditRLProof.RL.LinearSignLower
import Mathlib.Probability.Kernel.Representation
import Mathlib.Tactic

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Record earlier actions alongside the observed signs.
-/

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace BanditRLProof.RL.AngularLower

def actionCons {α : Type*} (x : α) (s : ℕ → α) : ℕ → α
  | 0 => x
  | i+1 => s i

def tapeSlot (n : ℕ) (h : List Bool) : Fin (n+1) :=
  ⟨min h.length n, by omega⟩

def pastActions {α : Type*} (x₀ : α)
    (f : List Bool → (ℕ → α) → I → α) {n : ℕ} (ω : Fin (n+1) → I) : List Bool → ℕ → α
  | [] => fun _ => x₀
  | _ :: h =>
    let s := pastActions x₀ f ω h
    actionCons (f h s (ω (tapeSlot n h))) s

def tapedAction {α : Type*} (x₀ : α)
    (f : List Bool → (ℕ → α) → I → α) {n : ℕ} (ω : Fin (n+1) → I) (h : List Bool) : α :=
  f h (pastActions x₀ f ω h) (ω (tapeSlot n h))

theorem action_cons_measurable {α : Type*} [MeasurableSpace α] :
    Measurable (fun z : α × (ℕ → α) => actionCons z.1 z.2) := by
  apply measurable_pi_lambda
  intro i
  cases i with
  | zero => exact measurable_fst
  | succ j => exact measurable_snd.eval

theorem tape_slot_before (n : ℕ) (h : List Bool) (hl : h.length ≤ n) :
    (tapeSlot n h).val = h.length := by
  exact min_eq_left hl

theorem past_step {α : Type*} (x₀ : α)
    (f : List Bool → (ℕ → α) → I → α) {n : ℕ} (ω : Fin (n+1) → I) (b : Bool) (h : List Bool) :
    pastActions x₀ f ω (b::h) = actionCons (tapedAction x₀ f ω h) (pastActions x₀ f ω h) := by
  rfl

end BanditRLProof.RL.AngularLower

import BanditRLProof.RL.HistoryActions
import Mathlib.Tactic

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace Tests.HistoryActionsCanary

open BanditRLProof.RL.AngularLower

theorem first_read (s : ℕ → ℝ) (x : ℝ) : actionCons x s 0 = x := rfl

theorem retains_second (s : ℕ → ℝ) (x : ℝ) : actionCons x s 2 = s 1 := rfl

theorem pushed_measurable :
    Measurable (fun z : ℝ × (ℕ → ℝ) => actionCons z.1 z.2) :=
  action_cons_measurable

theorem final_slot : (tapeSlot 2 [true,false]).val = 2 :=
  tape_slot_before 2 _ (by decide)

theorem extension_repeats : (tapeSlot 2 [true,true,false]).val = 2 := by decide

theorem first_record (f : List Bool → (ℕ → I) → I → I) (ω : Fin 2 → I) :
    pastActions 0 f ω [false] =
      actionCons (tapedAction 0 f ω []) (pastActions 0 f ω []) :=
  past_step _ _ _ _ _

end Tests.HistoryActionsCanary

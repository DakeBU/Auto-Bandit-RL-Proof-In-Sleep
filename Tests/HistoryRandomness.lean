import BanditRLProof.RL.HistoryRandomness
import Tests.HistoryActions
import Mathlib.Tactic

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace Tests.HistoryRandomnessCanary

open BanditRLProof.RL.AngularLower Tests.HistoryActionsCanary

theorem measurable_history :
    Measurable (fun ω : Fin 3 → I =>
      pastActions 0 (fun _ _ u => u) ω [true,false]) :=
  past_measurable _ _ (fun _ => measurable_snd) 2 _

theorem current_is_fresh :
    Measurable (fun ω : Fin 3 → I =>
      tapedAction 0 (fun _ _ u => u) ω [true]) :=
  taped_measurable _ _ (fun _ => measurable_snd) 2 _

theorem history_before_draw (f : List Bool → (ℕ → I) → I → I)
    (ω : Fin 3 → I) (z : I) :
    pastActions 0 f (Function.update ω 1 z) [false] = pastActions 0 f ω [false] :=
  past_update _ _ _ _ _ (by decide) _

theorem future_unused (f : List Bool → (ℕ → I) → I → I) (ω : Fin 3 → I) (z : I) :
    tapedAction 0 f (Function.update ω 2 z) [false] = tapedAction 0 f ω [false] :=
  taped_update_later _ _ _ _ _ (by decide) _

theorem changed_current (ω : Fin 3 → I) (z : I) :
    tapedAction 0 (fun _ _ u => u) (Function.update ω (tapeSlot 2 [true]) z) [true] = z :=
  taped_update_now 0 (fun _ _ u => u) ω [true] (by decide) z

end Tests.HistoryRandomnessCanary

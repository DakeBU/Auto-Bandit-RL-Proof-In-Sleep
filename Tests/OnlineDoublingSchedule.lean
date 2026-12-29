import BanditRLProof.OnlineDoublingSchedule
import Tests.OnlineDoublingBalls
import Tests.OnlineDoublingFeedback
import Tests.OnlineDoublingGuarantee

namespace Tests.OnlineDoublingScheduleCanary

open Finset BanditRL.OnlineConvex BanditRL.OnlineGradientDescent BanditRL.OnlineGamma BanditRL.OnlineEntropy BanditRL.OnlineEnsemble
open BanditRL.OnlineSubgradientDescent (currentSubgradient)
open scoped NNReal
open Tests.OnlineDoublingBallsCanary
open Tests.OnlineDoublingFeedbackCanary
open Tests.OnlineDoublingGuaranteeCanary

local notation "Changing" => (fun t : ℕ => fun i : Fin 2 => (t:ℝ) * (1 + (Fin.val i : ℝ)))
local notation "SameStep" => (fun _ : Fin 2 => (1:ℝ))
local notation "ScheduleLine" => (fun (_ : ℕ) (x : ℝ) => (x : EReal))

theorem first_two_steps : Changing 0 0 = 0 ∧ Changing 1 0 = 1 ∧ Changing 1 1 = 2 := by norm_num

theorem fixed_as_table {p y : ℕ → Fin 2 → ℝ} {g : ℕ → ℝ}
    (h : doublingRun 1 zero_lt_one 1 SameStep (1/6) ScheduleLine p y g 2) :
    scheduledRun 1 zero_lt_one 1 (fun _ => SameStep) (1/6) ScheduleLine p y g 2 :=
  (scheduled_fixed zero_lt_one 1 SameStep (1/6) ScheduleLine p y g).mpr h

theorem table_as_fixed {p y : ℕ → Fin 2 → ℝ} {g : ℕ → ℝ}
    (h : scheduledRun 1 zero_lt_one 1 (fun _ => SameStep) (1/6) ScheduleLine p y g 2) :
    doublingRun 1 zero_lt_one 1 SameStep (1/6) ScheduleLine p y g 2 :=
  (scheduled_fixed zero_lt_one 1 SameStep (1/6) ScheduleLine p y g).mp h

theorem table_run :
    ∃ p y g, scheduledRun 1 zero_lt_one 1 Changing (1/6) ScheduleLine p y g 2 ∧
      (∀ t < 2, g t = currentSubgradient (ScheduleLine t) (ensembleMix (p t) (y t))) ∧
      ∀ t ≤ 2, p t ∈ nonnegativeMassSimplex 2 1 ∧ ∀ i, 0 < p t i :=
  scheduled_exists zero_lt_one zero_lt_one Changing (1/6) ScheduleLine
    (fun t _ => line_support t)

theorem table_prefix {p p' y y' : ℕ → Fin 2 → ℝ} {g g' : ℕ → ℝ}
    (h : scheduledRun 1 zero_lt_one 1 Changing (1/6) ScheduleLine p y g 2)
    (h' : scheduledRun 1 zero_lt_one 1 (fun _ _ => 0) (1/6) ScheduleLine p' y' g' 2)
    (hs : ∀ t < 2, g t = currentSubgradient (ScheduleLine t) (ensembleMix (p t) (y t)))
    (hs' : ∀ t < 2, g' t = currentSubgradient (ScheduleLine t) (ensembleMix (p' t) (y' t))) :
    p 1 = p' 1 ∧ y 1 = y' 1 := by
  have earlier (s : ℕ) (h0 : s < 1) : ScheduleLine s = ScheduleLine s ∧
      Changing s = (fun _ => 0) := by
    have : s = 0 := by omega
    simp [this]
  have e := scheduled_prefix _ zero_lt_one h h' hs hs' (by decide : 1 ≤ 2) earlier
  exact ⟨e.1,e.2.1⟩

theorem table_final_positive :
    ∃ (p y : ℕ → Fin 2 → ℝ) (g : ℕ → ℝ),
      scheduledRun 1 zero_lt_one 1 Changing (1/6) ScheduleLine p y g 2 ∧ 0 < p 2 1 := by
  obtain ⟨p,y,g,h,_,hp⟩ := table_run
  exact ⟨p,y,g,h,(hp 2 le_rfl).2 1⟩

end Tests.OnlineDoublingScheduleCanary

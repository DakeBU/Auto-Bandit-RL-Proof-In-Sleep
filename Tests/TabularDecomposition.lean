import BanditRLProof.RL.TabularDecomposition
import Tests.TabularRollout
import Tests.TabularCalendar
import Tests.TabularModelError

namespace Tests.TabularDecompositionCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.TabularRolloutCanary
open Tests.TabularCalendarCanary
open Tests.TabularModelErrorCanary

local notation "DataX" => (fun _ _ : ℕ => (0 : Fin 1))
local notation "DataP" => (fun (_ : ℕ) (_ : Fin 1 × Fin 1) (_ : Fin 1) => (1 : ℝ))
local notation "DataB" => (fun (_ : ℕ) (_ : Fin 1 × Fin 1) => (0 : ℝ))
local notation "DataAct" => (fun (_ : ℕ) (_ : Fin 1) => (0 : Fin 1))
local notation "DataHp" => (fun _ : ℕ => (measurable_const : Measurable (fun _ : Fin 1 => (0 : Fin 1))))

theorem initial_policy (M : Model (Fin 1) (Fin 1)) :
    calendarValue M 1 DataB DataP 0 0 - RL.BellmanRank.returnAt M 1 DataAct DataHp 0 0 ≤
      ∑ h ∈ range 1, ∫ p, modelCharge M 1 DataB DataP h p ∂RL.BellmanRank.pairLaw M (Measure.dirac 0) DataAct h :=
  raw_policy_gap M 1 DataB DataP 0 DataAct DataHp
    (by intro h hh s u; rw [Subsingleton.elim u (DataAct h s)])

theorem observed_policy (M : Model (Fin 1) (Fin 1)) :
    calendarValue M 3 DataB DataP 0 0 - RL.BellmanRank.returnAt M 3 DataAct DataHp 0 0 ≤
      ∑ h ∈ range 3, ∫ p, modelCharge M 3 DataB DataP h p ∂RL.BellmanRank.pairLaw M (Measure.dirac 0) DataAct h :=
  raw_policy_gap M 3 DataB DataP 0 DataAct DataHp
    (by intro h hh s u; rw [Subsingleton.elim u (DataAct h s)])

theorem initial_selection (M : Model (Fin 1) (Fin 1)) :
    let π := calendarAction M 1 DataB DataP
    let hp : ∀ h, Measurable (π h) := fun _ => measurable_of_finite _
    calendarValue M 1 DataB DataP 0 0 - RL.BellmanRank.returnAt M 1 π hp 0 0 ≤
      ∑ h ∈ range 1, ∫ p, modelCharge M 1 DataB DataP h p ∂RL.BellmanRank.pairLaw M (Measure.dirac 0) π h :=
  chosen_policy_gap M 1 DataB DataP 0

theorem observed_selection (M : Model (Fin 1) (Fin 1)) :
    let π := calendarAction M 3 DataB DataP
    let hp : ∀ h, Measurable (π h) := fun _ => measurable_of_finite _
    calendarValue M 3 DataB DataP 0 0 - RL.BellmanRank.returnAt M 3 π hp 0 0 ≤
      ∑ h ∈ range 3, ∫ p, modelCharge M 3 DataB DataP h p ∂RL.BellmanRank.pairLaw M (Measure.dirac 0) π h :=
  chosen_policy_gap M 3 DataB DataP 0

theorem initial_record (M : Model (Fin 1) (Fin 1)) :
    let L := tabularLog 1 1 1 4 (1/2)
    let N := fun i p => stageVisits DataX DataX (1-(i+1)) 0 p
    let b := fun i p => tabularBonus 1 (1-(i+1)) L (N i p)
    let P := fun i p => stageModel DataX DataX (1-(i+1)) 0 p (DataP i p)
    calendarValue M 1 b P 0 0 - RL.BellmanRank.returnAt M 1 DataAct DataHp 0 0 ≤
      ∑ h ∈ range 1, ∫ p, modelCharge M 1 b P h p ∂RL.BellmanRank.pairLaw M (Measure.dirac 0) DataAct h := by
  intro L N b P
  exact lemma_6_5 M 0 DataX DataX 1 4 0 (1/2) DataP DataAct DataHp
    (by intro h hh s u; rw [Subsingleton.elim u (DataAct h s)])

theorem observed_record (M : Model (Fin 1) (Fin 1)) :
    let L := tabularLog 1 1 3 4 (1/2)
    let N := fun i p => stageVisits DataX DataX (3-(i+1)) 2 p
    let b := fun i p => tabularBonus 3 (3-(i+1)) L (N i p)
    let P := fun i p => stageModel DataX DataX (3-(i+1)) 2 p (DataP i p)
    calendarValue M 3 b P 0 0 - RL.BellmanRank.returnAt M 3 DataAct DataHp 0 0 ≤
      ∑ h ∈ range 3, ∫ p, modelCharge M 3 b P h p ∂RL.BellmanRank.pairLaw M (Measure.dirac 0) DataAct h := by
  intro L N b P
  exact lemma_6_5 M 0 DataX DataX 3 4 2 (1/2) DataP DataAct DataHp
    (by intro h hh s u; rw [Subsingleton.elim u (DataAct h s)])

end Tests.TabularDecompositionCanary

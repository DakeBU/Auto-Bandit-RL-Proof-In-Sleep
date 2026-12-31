import BanditRLProof.RL.TabularRollout

namespace Tests.TabularRolloutCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration

local notation "RollAct" => (fun (_ : ℕ) (_ : Fin 1) => (0 : Fin 1))
local notation "RollHp" => (fun _ : ℕ => (measurable_const : Measurable (fun _ : Fin 1 => (0 : Fin 1))))

theorem origin_pair (M : Model (Fin 1) (Fin 1)) :
    (RL.BellmanRank.rolloutLaw M (Measure.dirac 0) RollAct RollHp).map (fun w => (w 0, (0:Fin 1))) =
      RL.BellmanRank.pairLaw M (Measure.dirac 0) RollAct 0 :=
  pair_from_path M 0 RollAct RollHp 0

theorem later_pair (M : Model (Fin 2) (Fin 2)) :
    (RL.BellmanRank.rolloutLaw M (Measure.dirac 1) (fun _ => id)
      (fun _ => measurable_id)).map (fun w => (w 2,w 2)) =
      RL.BellmanRank.pairLaw M (Measure.dirac 1) (fun _ => id) 2 :=
  pair_from_path M 1 (fun _ => id) (fun _ => measurable_id) 2

theorem flat_charge (M : Model (Fin 1) (Fin 1)) (h : ℕ) :
    (∫ _ : Fin 1, (2:ℝ) ∂RL.BellmanRank.stateLaw M (Measure.dirac 0) RollAct h) -
      (∫ _ : Fin 1, (2:ℝ) ∂RL.BellmanRank.stateLaw M (Measure.dirac 0) RollAct (h+1)) ≤
      ∫ _ : Fin 1 × Fin 1, (0:ℝ) ∂RL.BellmanRank.pairLaw M (Measure.dirac 0) RollAct h :=
  average_step M 0 RollAct h (fun _ _ => 2) (fun _ _ => 0) (by intros; simp)

theorem signed_step (M : Model (Fin 1) (Fin 1)) :
    (∫ _ : Fin 1, (-1:ℝ) ∂RL.BellmanRank.stateLaw M (Measure.dirac 0) RollAct 0) -
      (∫ _ : Fin 1, (0:ℝ) ∂RL.BellmanRank.stateLaw M (Measure.dirac 0) RollAct 1) ≤
      ∫ _ : Fin 1 × Fin 1, (-1:ℝ) ∂RL.BellmanRank.pairLaw M (Measure.dirac 0) RollAct 0 := by
  simpa only [Nat.cast_zero,Nat.cast_one,zero_sub,sub_self,Nat.zero_add] using
    average_step M 0 RollAct 0 (fun h _ => (h:ℝ) - 1) (fun _ _ => -1) (by intros; simp)

theorem empty_cost (w : ℕ → ℝ) : (0:ℝ) ≤ ∑ h ∈ range 0, w h :=
  telescope_cost 0 (fun _ => 0) w rfl (by intro h hh; omega)

theorem offset_cost (x : ℝ) :
    x ≤ ∑ h ∈ range 2, if h = 0 then x+3 else (-3:ℝ) := by
  let u : ℕ → ℝ := fun h => if h = 0 then x else if h = 1 then -3 else 0
  apply telescope_cost 2 u _ (by simp [u])
  intro h hh
  interval_cases h <;> simp [u]

theorem empty_roll (M : Model (Fin 1) (Fin 1)) :
    (0:ℝ) ≤ ∑ h ∈ range 0, ∫ _ : Fin 1 × Fin 1, (1:ℝ) ∂RL.BellmanRank.pairLaw M (Measure.dirac 0) RollAct h :=
  episode_unroll M 0 RollAct 0 (fun _ _ => 0) (fun _ _ => 1) (by simp) (by intros; omega)

theorem negative_roll (M : Model (Fin 1) (Fin 1)) :
    (-2:ℝ) ≤ ∑ h ∈ range 2, ∫ _ : Fin 1 × Fin 1, (-1:ℝ) ∂RL.BellmanRank.pairLaw M (Measure.dirac 0) RollAct h := by
  simpa only [Nat.cast_zero, zero_sub] using
    episode_unroll M 0 RollAct 2 (fun h _ => (h:ℝ)-2) (fun _ _ => -1)
      (by intros; norm_num) (by intros; simp; linarith)

end Tests.TabularRolloutCanary

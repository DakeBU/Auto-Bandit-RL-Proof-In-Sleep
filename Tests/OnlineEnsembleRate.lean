import BanditRLProof.OnlineEnsembleRate
import Tests.OnlineEnsembleGrid
import Tests.OnlineEnsembleScales

namespace Tests.OnlineEnsembleRateCanary

open Finset BanditRL.OnlineGamma BanditRL.OnlineBregman BanditRL.OnlineEntropy BanditRL.OnlineEnsemble
open Tests.OnlineEnsembleGridCanary
open Tests.OnlineEnsembleScalesCanary

local notation "SmallCosts" => (fun i : Fin (gridDepth 1 + 1) => gridRadius 1 (Fin.val i))
local notation "NegativeFees" => (fun (_ : ℕ) (_ : Fin (gridDepth 1 + 1)) => (-1:ℝ))

theorem grid_unit_rate :
    scaleRate 1 (1 + Real.log ((∑ i, SmallCosts i) / SmallCosts 0)) = 1/6 := by
  have h := grid_rate (T := 1) (R := 1) (L := 1) (c := SmallCosts)
    (by norm_num) (by norm_num) (by norm_num) (fun i => by simp) tiny_budget
  norm_num at h
  exact h

theorem grid_negative_run :
    ∃ p, p 0 = scaleSeed SmallCosts 0 ∧
      scalePlay (1/6) SmallCosts NegativeFees p 1 := by
  rw [← grid_unit_rate]
  exact scale_tuned_exists 0 tiny_minimum.1 tiny_minimum.2 1 NegativeFees (fun _ _ => tiny_negative)

theorem grid_negative_control (p : ℕ → Fin (gridDepth 1 + 1) → ℝ)
    (hp : p 0 = scaleSeed SmallCosts 0) (run : scalePlay (1/6) SmallCosts NegativeFees p 1)
    (j : Fin (gridDepth 1 + 1)) :
    (∑ t ∈ range 1, ((∑ i, (-1) * p t i) - (-1))) ≤ 7 := by
  have h := grid_control (T := 1) (R := 1) (L := 1) (c := SmallCosts) (z := NegativeFees)
    (by norm_num) (by norm_num) (by norm_num) (fun i => by simp) hp tiny_budget
    (by norm_num; exact run) j
  rw [show gridRadius 1 j.val = 1 from tiny_unit j] at h
  norm_num at h ⊢
  exact h

theorem grid_scalar_check : (8:ℝ) ≤ 16 + 2 * Real.sqrt 3 := by
  have h := grid_join (T := 1) (b := 1) (M := 1)
    (by norm_num) (by norm_num) (by norm_num) tiny_budget
  norm_num at h
  linarith only [h]

theorem grid_first_bill (p : ℕ → Fin (gridDepth 1 + 1) → ℝ)
    (hp : p 0 = scaleSeed SmallCosts 0) :
    (∑ t ∈ range 1, ((∑ i, (-1) * p t i) - (-1))) = 0 := by
  have h := (scale_seed_valid 0 tiny_minimum.1 tiny_minimum.2).1.2
  rw [sum_range_one, hp]
  simp only [neg_one_mul,sum_neg_distrib,h,sub_self]

theorem grid_target_one (p : ℕ → Fin (gridDepth 1 + 1) → ℝ)
    (hp : p 0 = scaleSeed SmallCosts 0) (j : Fin (gridDepth 1 + 1)) :
    (1:ℝ) ≤ (∑ t ∈ range 1, ((∑ i, (-1) * p t i) - (-1))) + SmallCosts j * Real.sqrt (1:ℕ) := by
  rw [grid_first_bill p hp,tiny_unit]
  norm_num

theorem grid_unit_finish : (1:ℝ) ≤ 16 + 2 * Real.sqrt 3 := by
  obtain ⟨p,hp,run⟩ := grid_negative_run
  have h := grid_finish (T := 1) (R := 1) (L := 1) (c := SmallCosts) (z := NegativeFees)
    (D := 0) (G := 1) (by norm_num) (by norm_num) (by norm_num) (fun i => by simp)
    hp tiny_budget (by norm_num; exact run) (by norm_num) (fun j _ => grid_target_one p hp j)
  norm_num at h
  linarith only [h]

end Tests.OnlineEnsembleRateCanary

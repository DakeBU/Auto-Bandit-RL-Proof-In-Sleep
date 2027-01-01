import BanditRLProof.OnlineEnsembleScales
import Tests.OnlineEnsembleGrid

namespace Tests.OnlineEnsembleScalesCanary

open Finset BanditRL.OnlineGamma BanditRL.OnlineBregman BanditRL.OnlineEntropy BanditRL.OnlineEnsemble
open Tests.OnlineEnsembleGridCanary

local notation "TinyGrid" => (fun i : Fin (gridDepth 1 + 1) => gridRadius 1 (Fin.val i))

theorem tiny_unit (i : Fin (gridDepth 1 + 1)) : TinyGrid i = 1 := by
  have hi := i.isLt
  have h0 := height_one_exact
  have h : i.val = 0 := by omega
  simp [gridRadius,h]

theorem tiny_minimum : (∀ i, 0 < TinyGrid i) ∧ ∀ i, TinyGrid 0 ≤ TinyGrid i :=
  grid_min (T := 1) (R := 1) (L := 1) (by norm_num) (by norm_num) (fun i => by simp)

theorem two_level_ratio :
    (∑ i : Fin (gridDepth 4 + 1), 3 * gridRadius 5 i.val) / (3 * gridRadius 5 0) = 3 := by
  have h := grid_sum (T := 4) (R := 5) (L := 3)
    (c := fun i => 3 * gridRadius 5 i.val) (by norm_num) (by norm_num) (fun _ => rfl)
  have e : (2:ℝ) ^ (gridDepth 4 + 1) - 1 = 3 := by rw [height_four_exact]; norm_num
  exact h.trans e

theorem two_level_log :
    1 + Real.log 3 ≤ 3 + Real.log 2 := by
  have h := (grid_log (T := 4) (by norm_num)).2
  rw [height_four_exact] at h
  norm_num at h
  exact h

theorem tiny_budget : (1:ℝ) = 1 + Real.log ((2:ℝ) ^ (gridDepth 1 + 1) - 1) := by
  rw [height_one_exact]
  norm_num

theorem tiny_negative : ∀ i, |(-1:ℝ)| ≤ TinyGrid i := by
  intro i
  rw [tiny_unit]
  norm_num

end Tests.OnlineEnsembleScalesCanary

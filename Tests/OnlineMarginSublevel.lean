import BanditRLProof.OnlineMarginSublevel
import Tests.OnlineMarginSplit
import Mathlib.Tactic

open Finset
open scoped Classical

noncomputable section
namespace Tests.OnlineMarginSublevelCanary

open BanditRL.OnlineTraining Tests.OnlineMarginSplitCanary

theorem residual_mixed (a b : ℝ) (h : ∀ i, 0 ≤ fixedMargins mixedRows (a,b) i) : a = 0 := by
  have hz := fixed_nonnegative mixedRows _ ⟨(a,b),rfl⟩ h
  rw [split_coordinates] at hz
  exact congrFun hz 0

theorem mixed_attainment :
    ∃ u : ℝ × ℝ, ∀ x, marginLoss (fixedMargins mixedRows u) ≤
      marginLoss (fixedMargins mixedRows x) := by
  obtain ⟨_,⟨u,rfl⟩,h⟩ := attain_margin _ (fixed_nonnegative mixedRows)
  exact ⟨u,fun x => h _ ⟨x,rfl⟩⟩

theorem mixed_floor :
    ∃ B : ℝ, ∀ x, (∀ i, -1 ≤ fixedMargins mixedRows x i) → ‖fixedMargins mixedRows x‖ ≤ B := by
  obtain ⟨b,_,h⟩ := bounded_floor _ (fixed_nonnegative mixedRows) 1 zero_le_one
  exact ⟨b,fun x => h _ ⟨x,rfl⟩⟩

theorem masked_cost : marginLoss (fixedMargins mixedRows (0,8)) = 3 * Real.log 2 := by
  rw [split_coordinates]
  norm_num [marginLoss, Fin.sum_univ_succ]
  ring

theorem zero_scores : marginLoss (0 : Fin 0 → ℝ) = 0 := by simp [marginLoss]

theorem one_bad_score (s : ℝ) : s ≤ marginLoss (fun _ : Fin 1 => -s) := by
  simpa only [neg_le_neg_iff] using level_floor (fun _ : Fin 1 => -s) 0

end Tests.OnlineMarginSublevelCanary

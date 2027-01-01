import BanditRLProof.OnlineSignTails
import Tests.OnlineSignCount
import Mathlib.Tactic

open Finset MeasureTheory ProbabilityTheory BanditRLProof.KLUCB BanditRL.OnlineBetting
noncomputable section
namespace Tests.OnlineSignTailsCanary

open BanditRL.OnlineBinomial Tests.OnlineSignCountCanary

theorem five_of_sixteen : (upperSigns 2 1).card = 5 := by
  have a := upper_signs_card 2 1
  change (_:ℝ) = chooseTail 4 3 at a
  rw [chooseTail, show Icc 3 4 = ({3,4} : Finset ℕ) by decide] at a
  norm_num [Nat.choose] at a
  exact_mod_cast a

theorem ten_of_sixteen : (outerSigns 2 1).card = 10 := by
  rw [outer_signs_card _ _ (by decide), five_of_sixteen]

theorem outermost_two (m : ℕ) (hm : 0 < m) : (outerSigns m m).card = 2 := by
  have r := upper_signs_card m m
  rw [chooseTail, ← two_mul, Icc_self, sum_singleton, Nat.choose_self, Nat.cast_one] at r
  have c : (upperSigns m m).card = 1 := by exact_mod_cast r
  rw [outer_signs_card m m hm, c, mul_one]

theorem outer_zero : (outerSigns 1 0).card = 4 := by
  have e : outerSigns 1 0 = univ := by
    ext w
    simp [outerSigns, abs_nonneg]
  rw [e]
  simp

theorem overlapping_tails : (outerSigns 1 0).card < 2 * (upperSigns 1 0).card := by
  have a := upper_signs_card 1 0
  change (_:ℝ) = chooseTail 2 1 at a
  rw [chooseTail, show Icc 1 2 = ({1,2} : Finset ℕ) by decide] at a
  norm_num [Nat.choose] at a
  have b : (upperSigns 1 0).card = 3 := by exact_mod_cast a
  rw [outer_zero, b]
  decide

end Tests.OnlineSignTailsCanary

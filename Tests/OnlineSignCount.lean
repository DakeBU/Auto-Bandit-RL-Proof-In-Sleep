import BanditRLProof.OnlineSignCount
import Mathlib.Tactic

open Finset MeasureTheory ProbabilityTheory BanditRLProof.KLUCB BanditRL.OnlineBetting
noncomputable section
namespace Tests.OnlineSignCountCanary

open BanditRL.OnlineBinomial

theorem three_of_four :
    ((univ : Finset (Fin 4 → Bool)).filter fun w => (plusSet w).card = 3).card = 4 := by
  rw [plus_set_count]
  decide

theorem no_fifth_sign :
    ((univ : Finset (Fin 4 → Bool)).filter fun w => (plusSet w).card = 5).card = 0 := by
  rw [plus_set_count]
  decide

theorem empty_sum : (∑ _i : Fin 0, signedOutcome true) = 0 := by
  simp

theorem all_positive (m : ℕ) : (fun _ => true) ∈ upperSigns m m := by
  rw [upper_signs_iff]
  simp [plusSet, two_mul]

theorem too_far (m q : ℕ) (h : m < q) : upperSigns m q = ∅ := by
  ext w
  have hh := (plusSet w).card_le_univ
  rw [Fintype.card_fin] at hh
  simp only [upper_signs_iff, notMem_empty, iff_false]
  omega

end Tests.OnlineSignCountCanary

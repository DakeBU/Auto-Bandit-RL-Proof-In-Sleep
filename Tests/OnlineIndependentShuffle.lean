import BanditRLProof.OnlineIndependentShuffle
import Tests.OnlineEmpiricalLaw
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineLearning

noncomputable section
namespace Tests.OnlineIndependentShuffleCanary

open BanditRL.OnlineSampling Tests.OnlineEmpiricalLawCanary

def permuteBit (i : bit) : Equiv.Perm bit :=
  if i = 0 then Equiv.refl _ else flipBit

theorem choose_both_orders : Function.Bijective permuteBit := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by norm_num [bit, Fintype.card_perm, Nat.factorial]⟩
  intro i j h
  have e : permuteBit i 0 = permuteBit j 0 := congrArg (fun σ : Equiv.Perm bit => σ 0) h
  fin_cases i <;> fin_cases j <;> first | rfl | simp [permuteBit, flipBit] at e

def bothOrders : bit ≃ Equiv.Perm bit := Equiv.ofBijective _ choose_both_orders

abbrev fair := (PMF.uniformOfFintype bit).toMeasure
abbrev pairLaw := Measure.pi (fun _ : bit => fair)

theorem iid_flip :
    MeasurePreserving (fun (S : bit → bit) i => S (flipBit i)) pairLaw pairLaw :=
  iid_reordering fair flipBit

theorem iid_shuffle :
    MeasurePreserving (fun (p : bit × (bit → bit)) i => p.2 (bothOrders p.1 i))
      (fair.prod pairLaw) pairLaw :=
  uniform_reordering fair bothOrders

def value (x y i : bit) : bit := if i = 0 then x else y

theorem shuffle_unconditional :
    (∑ x : bit, ∑ y : bit, ∑ k : bit,
      bothOne (value x y (permuteBit k 0)) (value x y (permuteBit k 1))) / 8 = 1/4 := by
  norm_num [bit, Fin.sum_univ_two, bothOne, value, permuteBit, flipBit]

theorem replace_unconditional :
    (∑ x : bit, ∑ y : bit, ∑ i : bit, ∑ j : bit,
      bothOne (value x y i) (value x y j)) / 16 = 3/8 := by
  norm_num [bit, Fin.sum_univ_two, bothOne, value]

def decreasing (x y : bit) : ℝ := if x = 1 ∧ y = 0 then 1 else 0

theorem unsorted_pair :
    (∑ x : bit, ∑ y : bit, decreasing x y) / 4 = 1/4 := by
  simp only [bit, Fin.sum_univ_two]
  norm_num [decreasing]

theorem sorted_pair :
    (∑ x : bit, ∑ y : bit, decreasing (min x y) (max x y)) / 4 = 0 := by
  norm_num [bit, Fin.sum_univ_two, decreasing, min_def, max_def]

end Tests.OnlineIndependentShuffleCanary

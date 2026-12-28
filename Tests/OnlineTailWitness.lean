import BanditRLProof.OnlineTailWitness
import Tests.OnlineSignCount
import Tests.OnlineSignTails
import Mathlib.Tactic

open Finset MeasureTheory ProbabilityTheory BanditRLProof.KLUCB BanditRL.OnlineBetting
noncomputable section
namespace Tests.OnlineTailWitnessCanary

open BanditRL.OnlineBinomial Tests.OnlineSignCountCanary Tests.OnlineSignTailsCanary

theorem binomial_four :
    (fairBinomial 4).real {k | 3 ≤ k} = 5/16 := by
  have a := upper_signs_mass 2 1
  rw [five_of_sixteen] at a
  exact a.symm.trans (by norm_num)

theorem binomial_top_four :
    (fairBinomial 4).real {k | 4 ≤ k} = 1/16 := by
  have a := upper_signs_mass 2 2
  rw [upper_signs_card, chooseTail] at a
  change (∑ i ∈ Icc 4 4, (Nat.choose 4 i:ℝ)) / 2^4 = _ at a
  rw [Icc_self, sum_singleton, Nat.choose_self] at a
  exact a.symm.trans (by norm_num)

theorem lower_includes_center :
    (1/3:ℝ) ≤ ((upperSigns 2 0).card:ℝ)/16 := by
  have a := upper_signs_lower 2 0 (by decide) (by decide)
  norm_num [bernoulliKLCore] at a ⊢
  exact a

theorem zero_budget (F : (Fin (2*2) → Bool) → ℝ) (hf : ∀ w, 0 ≤ F w)
    (hs : (∑ w, F w) ≤ 0) :
    ∃ w ∈ outerSigns 2 1, F w = 0 := by
  obtain ⟨w, hw, hF⟩ := outer_signs_witness 2 1 (by decide) (by decide) (by decide)
    0 le_rfl F hf (by simpa using hs)
  exact ⟨w, mem_filter.mpr ⟨mem_univ _,hw⟩, le_antisymm (by simpa using hF) (hf w)⟩

theorem endpoint_witness (F : (Fin (2*1) → Bool) → ℝ) (hf : ∀ w, 0 ≤ F w)
    (hs : (∑ w, F w) ≤ 4) :
    ∃ w ∈ outerSigns 1 1, F w ≤
      3/2 * (2/Real.sqrt 2 + 1) * Real.exp (2*Real.log 2) := by
  obtain ⟨w, hw, hF⟩ := outer_signs_witness 1 1 le_rfl zero_lt_one le_rfl
    1 zero_le_one F hf (by norm_num; exact hs)
  refine ⟨w, mem_filter.mpr ⟨mem_univ _,hw⟩, ?_⟩
  norm_num [bernoulliKLCore] at hF ⊢
  exact hF

end Tests.OnlineTailWitnessCanary

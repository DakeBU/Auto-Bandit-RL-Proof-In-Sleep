import BanditRLProof.OnlineSingleDecision
import Tests.OnlineDecisionAverage
import Tests.OnlineRiskEvent
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineLearning

noncomputable section
namespace Tests.OnlineSingleDecisionCanary

open BanditRL.OnlineRisk Tests.OnlineConditionalRiskCanary Tests.OnlineDecisionAverageCanary Tests.OnlineRiskEventCanary

def choose (t : ℕ) (ω : ℕ → Bool) : segment :=
  if t = 0 then posPoint else if ω 0 then negPoint else posPoint

def budget (v : segment) (T : ℕ) := T * (1 - (v : ℝ)^2)

theorem choose_past (t : ℕ) :
    ∃ a : (Fin t → Bool) → segment, Measurable a ∧
      ∀ ω, choose t ω = a (observationPast toss t ω) := by
  by_cases h : t = 0
  · exact ⟨fun _ => posPoint, measurable_const, fun ω => by simp [choose, h]⟩
  · let i : Fin t := ⟨0, Nat.pos_of_ne_zero h⟩
    exact ⟨fun v => if v i then negPoint else posPoint, Measurable.of_discrete,
      fun ω => by simp [choose, observationPast, h, toss, i]⟩

theorem choose_square (i : ℕ) (ω : ℕ → Bool) : (choose i ω : ℝ)^2 = 1 := by
  unfold choose
  split_ifs <;> norm_num [posPoint, negPoint]

theorem budget_path (T : ℕ) (ω : ℕ → Bool) (v : segment) :
    comparatorRegret (fun t u => mixedLoss u (toss t ω)) (fun t => choose t ω) v T ≤
      budget v T := by
  unfold comparatorRegret budget
  rw [← sum_sub_distrib, ← nsmul_eq_mul, ← card_range T, ← sum_const, card_range]
  apply sum_le_sum
  intro i _
  simp only [mixedLoss, choose_square]
  split <;> linarith [(inside v).2]

theorem attained (T : ℕ) (v : segment) :
    population fair mixedLoss posPoint + budget posPoint T / T ≤
      population fair mixedLoss v + budget v T / T := by
  have h : 0 ≤ 1 - (v : ℝ)^2 := sub_nonneg.mpr (inside v).2
  simp only [mixed_mean, budget, posPoint, one_pow, sub_self, mul_zero, zero_div, add_zero]
  exact le_add_of_nonneg_right (by positivity)

theorem mixed_thousand :
    ∃ A : (ℕ → Bool) → segment, Measurable A ∧
      (∀ ω, (A ω : ℝ) = (1000 : ℝ)⁻¹ • ∑ t ∈ range 1000, (choose t ω : ℝ)) ∧
      1/2 ≤ law.real {ω | population fair mixedLoss (A ω) ≤ 7/10} := by
  obtain ⟨v, A, hv, ha, havg, _, hp⟩ := single_decision law fair segment _ mixed_convex
    mixedLoss mixed_measurable (fun v => (mixed_mean v).symm) mixed_range toss
    (fun i _ => toss_measure i) (iid 1000) (fun i _ => toss_law i)
    choose (fun t _ => choose_past t) (by decide) budget (budget_path 1000)
    (1/2) (by norm_num) (by norm_num) ⟨posPoint, attained 1000⟩
  refine ⟨A, ha, by simpa only [Nat.cast_ofNat] using havg, ?_⟩
  have h := hv posPoint
  rw [mixed_mean posPoint] at h
  simp only [budget, posPoint, one_pow, sub_self, mul_zero, zero_div,
    add_zero, Nat.cast_ofNat] at h
  have a : (1:ℝ)/2 ≤ 1 - 1/2 := by norm_num
  refine a.trans (hp.trans (measureReal_mono ?_))
  intro ω hω
  have endp := Tests.OnlineRiskConversionCanary.nontrivial_price
  simp only [budget, Nat.cast_ofNat] at hω
  exact le_trans hω ((add_le_add h le_rfl).trans endp)

theorem missing_feasibility : ((-1:ℝ) + 1) / 2 ∉ ({-1, 1} : Set ℝ) :=
  midpoint_infeasible.2.2

theorem reversed_midpoint :
    let F := fun x : ℝ => 1 - x^2
    (F (-1) + F 1) / 2 < F ((-1 + 1) / 2) :=
  midpoint_higher_risk.2.2.2.2

end Tests.OnlineSingleDecisionCanary

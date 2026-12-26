import BanditRLProof.OnlineRiskConversion
import Tests.OnlineConditionalRisk
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineLearning

noncomputable section
namespace Tests.OnlineRiskConversionCanary

open BanditRL.OnlineRisk Tests.OnlineConditionalRiskCanary

theorem constant_budget (ω : ℕ → Bool) (v : Bool) (T : ℕ) :
    comparatorRegret (fun t u => loss u (toss t ω)) (fun _ => false) v T ≤ 0 := by
  unfold comparatorRegret
  apply sub_nonpos.mpr
  apply sum_le_sum
  intro i _
  cases v
  · exact le_rfl
  · exact (unit_range false (toss i ω)).2

theorem constant_minimum (v : Bool) : population fair loss false ≤ population fair loss v := by
  cases v <;> norm_num [two_means]

theorem nontrivial_price :
    1/2 + 2 * Real.sqrt (2 * Real.log (2/(1/2)) / 1000) ≤ 7/10 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)/(1/2) by norm_num)
  have a : Real.sqrt (2 * Real.log (2/(1/2)) / 1000) ≤ 1/10 :=
    (Real.sqrt_le_iff).2 ⟨by norm_num, by linarith⟩
  linarith

theorem risk_at_thousand :
    1/2 ≤ law.real {ω | (∑ t ∈ range 1000, population fair loss (fixed false t ω)) /
      (1000 : ℝ) ≤ 7/10} := by
  obtain ⟨u, hu, hg⟩ := theorem_3_10 law fair loss Measurable.of_discrete unit_range toss
    (fun i _ => toss_measure i) (iid 1000) (fun i _ => toss_law i) (fixed false)
    (fun i _ => ⟨fun _ => false, measurable_const, fun _ => rfl⟩)
    (by decide) (fun _ _ => 0) (fun ω v => constant_budget ω v 1000)
    (1/2) (by norm_num) (by norm_num)
    ⟨false, fun v => add_le_add_left (constant_minimum v) _⟩
  have h := hu false
  rw [two_means false] at h
  norm_num at h
  simp only [Nat.cast_ofNat, zero_div, add_zero] at hg
  have price := nontrivial_price
  have a : (1:ℝ)/2 ≤ 1 - 1/2 := by norm_num
  refine a.trans (hg.trans (measureReal_mono ?_))
  intro ω hω
  exact le_trans hω ((add_le_add h le_rfl).trans price)

end Tests.OnlineRiskConversionCanary

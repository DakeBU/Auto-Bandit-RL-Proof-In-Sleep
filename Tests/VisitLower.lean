import BanditRLProof.RL.VisitLower
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.VisitLowerCanary

open BanditRLProof.PolicyGradient

abbrev stayLow : Kernel (Bool × Bool) Bool :=
  Kernel.deterministic (fun _ => false) (measurable_of_countable _)

def tableZero : Bool → Bool → ℝ := 0

def onePay (x : Bool × Bool) : ℝ := if x.2 then 1 else 0

def occupancy (γ : ℝ) (s : Bool) : ℝ :=
  letI := softmax_table_markov tableZero
  visits (planMass stayLow γ (Measure.dirac false) (softmaxTable tableZero)) s

def gainAt (γ : ℝ) (s a : Bool) : ℝ :=
  letI := softmax_table_markov tableZero
  advantage stayLow onePay γ (softmaxTable tableZero) (s,a)

theorem pay_range (x : Bool × Bool) : onePay x ∈ Set.Icc (0:ℝ) 1 := by
  unfold onePay
  split <;> simp

theorem low_bound {γ : ℝ} (hg : 0 ≤ γ) (hl : γ < 1) : 1-γ ≤ occupancy γ false := by
  letI := softmax_table_markov tableZero
  simpa [occupancy,measureReal_def] using visit_lower stayLow (softmaxTable tableZero)
    (Measure.dirac false) γ hg hl false

theorem covered_low : 0 < occupancy (1/2) false := by
  letI := softmax_table_markov tableZero
  exact visit_positive stayLow (softmaxTable tableZero) (Measure.dirac false)
    _ (by norm_num) (by norm_num) false (by simp [measureReal_def])

theorem unseen_high {γ : ℝ} (hg : 0 ≤ γ) (hl : γ < 1) : occupancy γ true = 0 := by
  letI := softmax_table_markov tableZero
  have h := (average_flow stayLow (softmaxTable tableZero) hg hl (Measure.dirac false)).1.2 true
  simpa [occupancy,incoming,stayLow,Kernel.deterministic_apply,measureReal_def] using h

theorem all_low {γ : ℝ} (hg : 0 ≤ γ) (hl : γ < 1) : occupancy γ false = 1 := by
  letI := softmax_table_markov tableZero
  have h := (average_flow stayLow (softmaxTable tableZero) hg hl (Measure.dirac false)).2.1
  rw [Fintype.sum_prod_type,Fintype.sum_bool] at h
  change occupancy γ true + occupancy γ false = 1 at h
  simpa [unseen_high hg hl] using h

theorem balanced_coin (s b : Bool) : softmaxProbability (tableZero s) b = 1/2 := by
  norm_num [softmaxProbability,softmaxDenominator,tableZero]

theorem gain_true (γ : ℝ) (hg : 0 ≤ γ) (hl : γ < 1) (s : Bool) :
    gainAt γ s true = 1/2 := by
  letI := softmax_table_markov tableZero
  have h := advantage_center stayLow (softmaxTable tableZero) γ hg hl onePay pay_range s
  rw [Fintype.sum_bool,softmax_table_mass,softmax_table_mass,balanced_coin,balanced_coin] at h
  have hq := (stationary_consistency stayLow (softmaxTable tableZero) pay_range hg hl).2
  simp only [advantage,hq,onePay,stayLow,Kernel.deterministic_apply,if_true,Bool.false_eq_true,
    if_false] at h
  simp only [gainAt,advantage,hq,onePay,stayLow,Kernel.deterministic_apply,if_true]
  linarith

end Tests.VisitLowerCanary

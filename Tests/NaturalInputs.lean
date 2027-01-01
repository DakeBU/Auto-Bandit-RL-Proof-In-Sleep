import BanditRLProof.RL.NaturalInputs
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace Tests.NaturalInputsCanary

open BanditRLProof.PolicyGradient

abbrev stay : Kernel (Bool × Bool) Bool :=
  Kernel.deterministic Prod.fst (measurable_of_countable _)
abbrev flat : Bool → Bool → ℝ := 0
abbrev localV := logitReturn stay (Measure.dirac false) (1/2) lockedPay
abbrev remoteV := logitReturn stay (Measure.dirac true) (1/2) lockedPay
abbrev Param := EuclideanSpace ℝ (Bool × Bool)

theorem stay_apply (x : Bool × Bool) : stay x = Measure.dirac x.1 := by
  rw [stay,Kernel.deterministic_apply]

abbrev localWeight := policyVisits stay (Measure.dirac false) (1/2) flat
abbrev remoteWeight := policyVisits stay (Measure.dirac true) (1/2) flat
abbrev refTable := discountedAdvantage stay (1/2) lockedPay flat

theorem inverse_zero : penroseInverse (0 : Param →ₗ[ℝ] Param) = 0 :=
  penrose_unique _ _ _ (penrose_inverse_spec _) (by simp [PenrosePair])

theorem local_distribution :
    (∀ s, 0 ≤ localWeight s) ∧ ∑ s, localWeight s = 1 :=
  policy_visits_law stay _ _ (by norm_num) (by norm_num) _

theorem local_absent : localWeight true = 0 := locked_missing_state stay stay_apply

theorem local_present : localWeight false = 1 := by
  have h := local_distribution.2
  rw [Fintype.sum_bool, local_absent, zero_add] at h
  exact h

theorem remote_present : 0 < remoteWeight true := by
  letI := softmax_table_markov flat
  exact visit_positive stay _ (Measure.dirac true) (1/2) (by norm_num) (by norm_num) _ (by simp [measureReal_def])

theorem initial_only :
    policyVisits stay (Measure.dirac true) 0 flat false = 0 := by
  letI := softmax_table_markov flat
  have h := (average_flow stay (softmaxTable flat) (le_refl (0:ℝ))
    zero_lt_one (Measure.dirac true)).1.2 false
  simpa [policyVisits, measureReal_def] using h

theorem normalized_center (s : Bool) : logitRowMean flat refTable s = 0 :=
  discounted_advantage_center stay _ (by norm_num) (by norm_num) lockedPay locked_pay_range flat s

theorem high_entry : refTable (true,true) = 1 := by
  change (1-(1/2:ℝ))⁻¹ * lockedAdv stay true true = 1
  rw [locked_advantage stay stay_apply]
  norm_num

theorem low_entry : refTable (true,false) = -1 := by
  change (1-(1/2:ℝ))⁻¹ * lockedAdv stay true false = -1
  rw [locked_advantage stay stay_apply]
  norm_num

end Tests.NaturalInputsCanary

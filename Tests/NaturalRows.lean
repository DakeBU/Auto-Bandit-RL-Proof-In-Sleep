import BanditRLProof.RL.NaturalRows
import Tests.RowTilt
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace Tests.NaturalRowsCanary

open BanditRLProof.PolicyGradient Tests.RowTiltCanary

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

theorem local_absent : localWeight true = 0 := locked_missing_state stay stay_apply

theorem remote_positive : 0 < remoteWeight true := by
  letI := softmax_table_markov flat
  exact visit_positive stay _ (Measure.dirac true) (1/2) (by norm_num)
    (by norm_num) _ (by simp [measureReal_def])

theorem zero_selected (a : Bool) :
    naturalDirection stay (Measure.dirac false) (1/2) lockedPay flat (true,a) = 0 :=
  natural_direction_unvisited stay _ _ _ _ _ local_absent a

theorem positive_selected (a : Bool) :
    naturalDirection stay (Measure.dirac true) (1/2) lockedPay flat (true,a) =
      refTable (true,a) + logitRowMean flat
        (naturalDirection stay (Measure.dirac true) (1/2) lockedPay flat) true :=
  natural_direction_supported stay _ _ (by norm_num) (by norm_num)
    lockedPay locked_pay_range flat _ remote_positive a

theorem no_change (η : ℝ) :
    naturalStep stay (Measure.dirac false) (1/2) lockedPay η flat true = flat true :=
  (natural_step_unvisited stay _ _ _ η _ _ local_absent).1

theorem same_probabilities (η : ℝ) :
    softmaxProbability (naturalStep stay (Measure.dirac false) (1/2) lockedPay η flat true) =
      softmaxProbability (flat true) :=
  (natural_step_unvisited stay _ _ _ η _ _ local_absent).2

end Tests.NaturalRowsCanary

import BanditRLProof.RL.CoveredIteration
import Tests.RowTilt
import Tests.NaturalRows
import Tests.NaturalTilt
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace Tests.CoveredIterationCanary

open BanditRLProof.PolicyGradient Tests.RowTiltCanary Tests.NaturalRowsCanary Tests.NaturalTiltCanary

abbrev solo : Kernel (Unit × Bool) Unit :=
  Kernel.deterministic Prod.fst (measurable_of_countable _)

theorem singleton_start (s : Unit) : 0 < (Measure.dirac ()).real {s} := by
  cases s
  rw [measureReal_def, Measure.dirac_apply_of_mem (Set.mem_singleton ()), ENNReal.toReal_one]
  exact zero_lt_one

theorem full_offset (η : ℝ) (θ : Unit → Bool → ℝ) :
    letI := softmax_table_markov θ
    ∃ v : Unit → ℝ, ∀ s a, naturalStep solo (Measure.dirac ()) 0 (fun _ => 0) η θ s a =
      θ s a + η / (1-0) * advantage solo (fun _ => 0) 0 (softmaxTable θ) (s,a) + η * v s :=
  (lemma_10_6_full_start solo _ 0 le_rfl zero_lt_one (fun _ => 0)
    (fun _ => ⟨le_rfl, zero_le_one⟩) η θ singleton_start).1

theorem full_policy (η : ℝ) (θ : Unit → Bool → ℝ) (a : Bool) :
    letI := softmax_table_markov θ
    softmaxProbability (naturalStep solo (Measure.dirac ()) 0 (fun _ => 0) η θ ()) a =
      softmaxProbability (θ ()) a *
        Real.exp (η / (1-0) * advantage solo (fun _ => 0) 0 (softmaxTable θ) ((),a)) /
          rowPartition (θ ()) (fun i => advantage solo (fun _ => 0) 0 (softmaxTable θ) ((),i))
            (η / (1-0)) :=
  (lemma_10_6_full_start solo _ 0 le_rfl zero_lt_one (fun _ => 0)
    (fun _ => ⟨le_rfl, zero_le_one⟩) η θ singleton_start).2 () a

theorem missing_offset :
    let η := Real.log 2
    let z := naturalStep stay (Measure.dirac false) (1/2) lockedPay η flat
    ¬ ∃ v : Bool → ℝ, ∀ s a, z s a = η / (1-1/2) * lockedAdv stay s a + η * v s :=
  locked_natural_offset stay stay_apply

theorem missing_paying_probability :
    softmaxProbability (naturalStep stay (Measure.dirac false) (1/2)
      lockedPay (Real.log 2) flat true) true = 1/2 :=
  (locked_natural_policy stay stay_apply).1

theorem change_initial_law :
    softmaxProbability (naturalStep stay (Measure.dirac false) (1/2)
      lockedPay (Real.log 2) flat true) true < softmaxProbability (trained (Real.log 2) true) true := by
  rw [missing_paying_probability, visited_paying_probability]
  norm_num

end Tests.CoveredIterationCanary

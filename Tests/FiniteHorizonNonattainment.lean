import BanditRLProof.RL.TwoRoundNonattainment

open MeasureTheory BanditRLProof.DiscountedRL BanditRLProof.FiniteHorizonRL.TwoRounds
noncomputable section
namespace Tests.TwoRounds

/-- First take 0. After an off-support forced first action n, repeat n. -/
def echo : Policy Unit ℕ
  | [], _ => ⟨Measure.dirac 0,inferInstance⟩
  | (_,n) :: _, _ => ⟨Measure.dirac n,inferInstance⟩

theorem off_support : total echo = 0 ∧ afterFirst echo 99 = 99 / 100 := by
  have h (n : ℕ) : afterFirst echo n = payoff n := by
    change (∫ b, payoff b ∂Measure.dirac n) = _
    rw [integral_dirac]
  constructor
  · change (∫ a, afterFirst echo a ∂Measure.dirac 0) = _
    rw [integral_dirac,h]
    norm_num [payoff]
  · rw [h]
    norm_num [payoff]

theorem improve (π : Policy Unit ℕ) : ∃ ρ, total π < total ρ := by
  by_contra! h
  exact nonattainment.2.2.2.2.2.2.2.2 ⟨π,h⟩

#print axioms nonattainment
#print axioms off_support
#print axioms improve
end Tests.TwoRounds

import BanditRLProof.OnlineKTAdvice
open Finset BanditRL.OnlineLearning BanditRL.OnlineEntropy.KLBoundary BanditRL.OnlineExperts
noncomputable section
namespace Tests.BetCanary

def prior : Fin 2 → ℝ := ![1,0]
def other : Fin 2 → ℝ := ![0,1]
def losses (_ : ℕ) : Fin 2 → ℝ := ![1,-1]

theorem no_revival (B : Bettor) (t : ℕ) :
    predict prior 1 losses B t = prior := by
  have hp : prior ∈ stdSimplex ℝ (Fin 2) := by
    exact ⟨by intro i; fin_cases i <;> norm_num [prior],by norm_num [prior,Fin.sum_univ_two]⟩
  have hz : bets prior 1 losses B t 1 = 0 := by simp [bets,stake,prior]
  have he : predict prior 1 losses B t 1 = 0 := by
    unfold predict advice
    split
    · rw [hz]; simp
    · rfl
  have h : ∑ i, predict prior 1 losses B t i = 1 := (advice_mem prior hp _).2
  rw [Fin.sum_univ_two,he,add_zero] at h
  funext i
  fin_cases i
  · exact h
  · exact he

theorem outside_support :
    prior ∈ stdSimplex ℝ (Fin 2) ∧ other ∈ stdSimplex ℝ (Fin 2) ∧
    (∀ t i, |losses t i| ≤ 1) ∧ ¬ covered prior other ∧ finiteKL other prior = 0 ∧
    comparatorRegret (expertLoss losses) (predict prior 1 losses ktBettor) other 8 = 16 ∧
    Real.sqrt (8 * 8 * (finiteKL other prior + Real.log 8 / 2 + 1)) <
      comparatorRegret (expertLoss losses) (predict prior 1 losses ktBettor) other 8 := by
  have hk : finiteKL other prior = 0 := by norm_num [finiteKL,other,prior,Fin.sum_univ_two]
  have hr : comparatorRegret (expertLoss losses) (predict prior 1 losses ktBettor) other 8 = 16 := by
    unfold comparatorRegret
    simp only [no_revival]
    norm_num [expertLoss,losses,prior,other,Fin.sum_univ_two]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_,hk,hr,?_⟩
  · intro i; fin_cases i <;> norm_num [prior]
  · norm_num [prior,Fin.sum_univ_two]
  · intro i; fin_cases i <;> norm_num [other]
  · norm_num [other,Fin.sum_univ_two]
  · intro t i; fin_cases i <;> norm_num [losses]
  · intro h
    have hh := h 1 (by norm_num [other])
    norm_num [prior] at hh
  · rw [hr,hk,Real.sqrt_lt' (by norm_num)]
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow]
    push_cast
    linarith

theorem first_change :
    predict (uniformLaw 2) 1 losses ktBettor 0 = uniformLaw 2 ∧
    bets (uniformLaw 2) 1 losses ktBettor 1 1 = 1/8 ∧
    predict (uniformLaw 2) 1 losses ktBettor 1 = other := by
  have zero (i) : bets (uniformLaw 2) 1 losses ktBettor 0 i = 0 := by
    rw [kt_bets]
    simp [coinTotal,BanditRL.OnlineKT.ktPrefix]
  have first (i) : bets (uniformLaw 2) 1 losses ktBettor 1 i = other i / 8 := by
    rw [kt_bets]
    simp only [coinTotal,BanditRL.OnlineKT.ktPrefix,sum_range_one,update_coins,funext zero]
    fin_cases i <;> norm_num [outcome,advice,posSum,losses,uniformLaw,other,Fin.sum_univ_two]
  refine ⟨?_,by rw [first];norm_num [other],?_⟩
  · funext i
    simp [predict,advice,posSum,zero]
  · funext i
    fin_cases i <;> norm_num [predict,advice,posSum,first,other,Fin.sum_univ_two]

#print axioms no_revival
#print axioms outside_support
#print axioms first_change
end Tests.BetCanary

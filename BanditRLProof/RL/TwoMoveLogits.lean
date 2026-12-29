import BanditRLProof.RL.TwoMoveValue

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 111–112 and 115–116.
Reconstruct the displayed unweighted two-move expectation and both active probabilities at all three parameter tables. The arithmetic midpoint is a midpoint in the full logit space.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

def pairedLogits (z : ℝ) (s : Fin 5) (a : Bool) : ℝ :=
  if (s,a) = (0,false) ∨ (s,a) = (1,true) then z else 0

def twoMoveMean (r : ℝ) (θ : Fin 5 → Bool → ℝ) : ℝ :=
  ∑ a, softmaxProbability (θ 0) a *
    (forkPay r (0,a) + ∑ b, softmaxProbability (θ (forkStep (0,a))) b *
      forkPay r (forkStep (0,a),b))

theorem two_move_mean (r : ℝ) (θ : Fin 5 → Bool → ℝ) :
    twoMoveMean r θ = softmaxProbability (θ 0) false * softmaxProbability (θ 1) true * r := by
  norm_num [twoMoveMean,Fintype.sum_bool,forkStep,forkPay,show (2:Fin 5) ≠ 1 by decide]
  ring

theorem fork_row_probabilities :
    softmaxProbability (pairedLogits (Real.log 3) 0) false = 3/4 ∧ softmaxProbability (pairedLogits (Real.log 3) 1) true = 3/4 ∧
    softmaxProbability (pairedLogits (-Real.log 3) 0) false = 1/4 ∧ softmaxProbability (pairedLogits (-Real.log 3) 1) true = 1/4 ∧
    softmaxProbability (pairedLogits 0 0) false = 1/2 ∧ softmaxProbability (pairedLogits 0 1) true = 1/2 := by
  norm_num [softmaxProbability,softmaxDenominator,Fintype.sum_bool,pairedLogits,
    Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 3)]

theorem fork_midpoint :
    ((1:ℝ)/2) • pairedLogits (Real.log 3) + ((1:ℝ)/2) • pairedLogits (-Real.log 3) = pairedLogits 0 := by
  funext s a
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,pairedLogits]
  split <;> ring

theorem fork_endpoints (r : ℝ) :
    twoMoveMean r (pairedLogits (Real.log 3)) = 9/16 * r ∧
    twoMoveMean r (pairedLogits (-Real.log 3)) = 1/16 * r ∧
    twoMoveMean r (pairedLogits 0) = 1/4 * r := by
  obtain ⟨p,q,m,n,u,v⟩ := fork_row_probabilities
  rw [two_move_mean,two_move_mean,two_move_mean,p,q,m,n,u,v]
  constructor
  · ring
  constructor <;> ring

end BanditRLProof.PolicyGradient

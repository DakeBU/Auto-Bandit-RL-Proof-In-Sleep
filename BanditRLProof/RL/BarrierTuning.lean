import BanditRLProof.RL.BarrierStepCount

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 122–124.
The chosen weight gives the target error exactly. Substitution in the step-count expression yields the sufficient scalar budget with coefficient 320.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

def barrierWeight (γ ε M : ℝ) : ℝ := ε * (1-γ) / (2 * M)

theorem tuned_barrier_identity (γ ε M : ℝ) (hlt : γ < 1) (he : 0 < ε) (hM : 1 ≤ M) :
    0 < barrierWeight γ ε M ∧ 2 * barrierWeight γ ε M / (1-γ) * M = ε := by
  have hd := sub_pos.mpr hlt
  have hm : 0 < M := lt_of_lt_of_le zero_lt_one hM
  unfold barrierWeight
  constructor
  · positivity
  · field_simp

theorem tuned_barrier_size (γ ε M : ℝ) (hlt : γ < 1) (he : 0 < ε) (hM : 1 ≤ M) (hu : ε ≤ 1 / (1-γ)) :
    barrierWeight γ ε M ≤ 1 / 2 := by
  have hd := sub_pos.mpr hlt
  unfold barrierWeight
  calc
    _ ≤ ε * (1-γ) / (2 * 1) := by
      apply div_le_div_of_nonneg_left (mul_pos he hd).le (by norm_num)
      gcongr
    _ ≤ _ := by linarith [(le_div_iff₀ hd).mp hu]

theorem barrier_iteration_budget (γ ε M n m β : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (he : 0 < ε) (hu : ε ≤ 1 / (1-γ)) (hM : 1 ≤ M) (hn : 1 ≤ n) (hm : 0 < m)
    (hb : β ≤ 8 * γ / (1-γ)^3 + 2 * barrierWeight γ ε M / n) :
    2 * β * (1 / (1-γ)) / (barrierWeight γ ε M / (2*n*m))^2 ≤
      320 * n^2 * m^2 / ((1-γ)^6 * ε^2) * M^2 := by
  have hd := sub_pos.mpr hlt
  have hp : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hm' : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hk := (tuned_barrier_identity γ ε M hlt he hM).1
  have hsmall : barrierWeight γ ε M ≤ 1 :=
    (tuned_barrier_size γ ε M hlt he hM hu).trans (by norm_num)
  rw [barrier_stationarity_steps _ _ _ _ _ hlt hk hp hm]
  refine (barrier_step_envelope γ _ n m β hγ hlt hk hn hm hb hsmall).trans_eq ?_
  unfold barrierWeight
  field_simp
  ring

end BanditRLProof.PolicyGradient

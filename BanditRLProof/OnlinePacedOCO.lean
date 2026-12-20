import BanditRLProof.OnlinePacedBetting
import BanditRLProof.OnlineLambert

/-!
Orabona v10, p. 222, (13.10). The known-horizon fraction is
applied to negated, normalized supporting slopes. Lemma 13.6 turns the
wealth floor into a guarantee for all real comparators.
-/

open Finset BanditRL.OnlineLearning BanditRL.OnlineConvex BanditRL.OnlineKT
noncomputable section
namespace BanditRL.OnlineExperts
variable (T : ℕ) (ε L : ℝ) (g : ℕ → ℝ)

def pacePlay (t : ℕ) :=
  stake (paced ((T:ℝ)/4)) ε (fun j => -g j / L) t

theorem scaled_conjugate (α β : ℝ) (ha : 0 < α) (hb : 0 < β) (u x : ℝ) :
    u*x - β * Real.exp (x^2 / (2*α)) ≤
    |u| * Real.sqrt (2*α*Real.log (1 + Real.sqrt α * |u| / β)) - β := by
  obtain ⟨he,h1,h2,h3⟩ := exp_square_conjugate α β ha hb u
  refine le_trans ?_ (h1.trans (h2.trans h3))
  rw [← EReal.coe_le_coe_iff,← he,EReal.coe_sub,mul_comm u x]
  exact le_iSup (fun z : ℝ => (inner ℝ u z : EReal) -
    ((β * Real.exp (z^2/(2*α)) : ℝ) : EReal)) x

/-- The coefficient 19 bounds the rescaled exponential in the conjugate estimate. -/
theorem exp_coefficient (n : ℝ) (hn : 0 < n) :
    Real.sqrt (5*n/2) * Real.exp 1 ≤ Real.sqrt (19*n) := by
  have he : Real.exp 1 ^ 2 ≤ 38/5 := by
    nlinarith [Real.exp_one_lt_d9,Real.exp_pos 1]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left he hn.le]

theorem pace_envelope (n ε u x : ℝ) (hn : 0 < n) (hε : 0 < ε) :
    u*x ≤ |u| * Real.sqrt (5*n*Real.log (|u| * Real.sqrt (19*n)/ε+1)) +
      ε * Real.exp (x^2/(5*n)-1) := by
  have h := scaled_conjugate (5*n/2) (ε / Real.exp 1) (by positivity) (by positivity) u x
  rw [show 2*(5*n/2) = 5*n by ring] at h
  have hl : 1 + Real.sqrt (5*n/2) * |u| / (ε / Real.exp 1) ≤ |u| * Real.sqrt (19*n)/ε+1 := by
    rw [add_comm 1,div_div_eq_mul_div,mul_comm _ |u|,mul_assoc]
    gcongr
    exact exp_coefficient n hn
  have hlog := Real.log_le_log (by positivity) hl
  have hr := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hlog (show 0 ≤ 5*n by positivity))) (abs_nonneg u)
  rw [Real.exp_sub,show ε * (Real.exp (x^2/(5*n)) / Real.exp 1) =
    ε / Real.exp 1 * Real.exp (x^2/(5*n)) by ring]
  linarith only [h,hr,show 0 < ε / Real.exp 1 by positivity]

/-- Prediction uses the announced horizon and the gradients strictly before this round. -/
theorem play_past (t : ℕ) (g' : ℕ → ℝ) (he : ∀ j < t, g j = g' j) :
    pacePlay T ε L g t = pacePlay T ε L g' t := by
  have h : (fun j : Fin t => -g j.val/L) = (fun j : Fin t => -g' j.val/L) := by
    funext j
    rw [he j.val j.isLt]
  simp only [pacePlay,stake,h]

theorem pay_identity (t : ℕ) :
    betBank (paced ((T:ℝ)/4)) ε (fun j => -g j / L) t =
      ε - ∑ j ∈ range t, g j / L * pacePlay T ε L g j := by
  simp only [betBank,neg_div,neg_mul,sum_neg_distrib,sub_eq_add_neg,pacePlay]

/-- The account balance is initial capital minus normalized linear loss. -/
theorem play_update (t : ℕ) :
    pacePlay T ε L g t = fraction ((T:ℝ)/4) (fun j => -g j/L) t *
      (ε - ∑ j ∈ range t, g j/L * pacePlay T ε L g j) := by
  rw [← pay_identity,pace_bank]
  exact pace_stake _ _ _ _

/-- Equation (13.10) with bounded supporting slopes at the actual plays. -/
theorem play_regret (ht : 1 ≤ T) (hε : 0 < ε) (hL : 0 < L)
    (loss : ℕ → ℝ → ℝ)
    (hg : ∀ t < T, g t ∈ SourceSubdifferential (fun x => (loss t x : EReal)) (pacePlay T ε L g t))
    (hb : ∀ t < T, |g t| ≤ L) (u : ℝ) :
    comparatorRegret loss (pacePlay T ε L g) u T ≤
      |u| * L * Real.sqrt (5*(T:ℝ)*Real.log (|u| * Real.sqrt (19*(T:ℝ))/ε+1)) + L*ε := by
  let c := fun j => -g j/L
  have hc (t : ℕ) (h : t < T) : |c t| ≤ 1 := by
    unfold c
    rw [abs_div,abs_neg,abs_of_pos hL]
    exact (div_le_one hL).mpr (hb t h)
  have hw := pace_pays ((T:ℝ)/4) (by positivity) T ε hε c hc
  rw [pace_special ht] at hw
  have he := (pace_envelope T ε u (ktPrefix c T) (by positivity) hε).trans
    (add_le_add_right hw _)
  unfold comparatorRegret
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ t ∈ range T, g t * (pacePlay T ε L g t - u) := by
      apply sum_le_sum
      intro t h
      have hs := hg t (mem_range.mp h) u
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hs
      change loss t (pacePlay T ε L g t) + (u - pacePlay T ε L g t) * g t ≤ loss t u at hs
      linarith only [hs]
    _ = L * (ε - betBank (paced ((T:ℝ)/4)) ε c T + u * ktPrefix c T) := by
      dsimp [c]
      rw [pay_identity,sub_sub_cancel,ktPrefix,Finset.mul_sum,← sum_add_distrib,Finset.mul_sum]
      apply sum_congr rfl
      intro t _
      field_simp
      ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left he hL.le]

/-- At initial capital equal to the square root of T, the coefficient is independent of T. -/
theorem play_sqrt (ht : 1 ≤ T) (hε : 0 < ε) (hL : 0 < L)
    (loss : ℕ → ℝ → ℝ)
    (hg : ∀ t < T, g t ∈ SourceSubdifferential (fun x => (loss t x : EReal)) (pacePlay T ε L g t))
    (hb : ∀ t < T, |g t| ≤ L) (u : ℝ) (hq : ε = Real.sqrt (T:ℝ)) :
    comparatorRegret loss (pacePlay T ε L g) u T ≤
          (|u| * L * Real.sqrt (5*Real.log (|u| * Real.sqrt 19+1)) + L) * Real.sqrt (T:ℝ) := by
  refine (play_regret T ε L g ht hε hL loss hg hb u).trans_eq ?_
  have hp : 0 < Real.sqrt (T:ℝ) := by positivity
  rw [hq,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 19),← mul_assoc |u|,
    mul_div_cancel_right₀ _ hp.ne']
  rw [show 5 * (T:ℝ) * Real.log (|u| * Real.sqrt 19 + 1) =
    (T:ℝ) * (5 * Real.log (|u| * Real.sqrt 19 + 1)) by ring,
    Real.sqrt_mul (by positivity : (0:ℝ) ≤ T)]
  ring

end BanditRL.OnlineExperts

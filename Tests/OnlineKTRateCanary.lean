import BanditRLProof.OnlineKTRate
import BanditRLProof.OnlineKTCounterexample

noncomputable section
namespace Tests.OnlineKTRateCanary
open BanditRL.OnlineKTRate BanditRL.OnlineKT.ScalarWitness
open BanditRL.OnlineMagnitudeDirection BanditRL.OnlineLearning

def f (i : ℕ) : ℝ →L[ℝ] ℝ := g (i+1) • ContinuousLinearMap.id ℝ ℝ

theorem same_domain : ball ℝ = unitBall := by
  have inj (a b : BanditRL.OnlineGradientDescent.Domain ℝ)
      (h : a.carrier = b.carrier) : a = b := by
    cases a
    cases b
    simp_all
  apply inj
  ext x
  simp [ball,unitBall,abs_le]

theorem same_rule : play (osd 1) (kt 1 1) f = xPlay := by
  have he : eta 1 = schedule := by funext t; simp [eta,schedule]
  have hd : direction (osd 1) f = vPlay := by
    rw [direction_eq,he,same_domain]
    rfl
  have hs : BanditRL.OnlineMagnitudeDirection.slope (osd 1) f = slopes := by
    funext t
    rw [BanditRL.OnlineMagnitudeDirection.slope,hd]
    rfl
  funext t
  rw [play,scale_eq,hd,hs]
  rfl

theorem bracket :
    100 * (Real.sqrt (Real.log (Real.exp 1 * 100 * 512 + 1)) + 1) * Real.sqrt (2 * 512) + 1 <
      comparatorRegret losses xPlay 100 512 ∧
    comparatorRegret losses xPlay 100 512 ≤ guarantee 1 1 512 100 := by
  obtain ⟨hl,hg,_,bad⟩ := algorithm_violation
  refine ⟨bad,?_⟩
  have lip : ∀ t < 512, ∀ x y, |losses t x - losses t y| ≤ 1 * ‖x-y‖ :=
    fun t _ x y => by simpa using hl t x y
  have h := (replacement (E := ℝ) 1 1 one_pos one_pos 512 losses lip).1 f
    (fun i _ v => (hg i _ v).le) 100
  rw [same_rule] at h
  simpa only [Real.norm_eq_abs,abs_of_pos (show (0:ℝ)<100 by norm_num)] using h

example (ε L : ℝ) (he : 0 < ε) (hl : 0 < L) (loss : ℕ → ℝ → ℝ) :
    comparatorRegret loss
      (play (osd L) (kt ε L) (runFeedback (osd L) (kt ε L) loss)) 0 0 ≤ L*ε := by
  have h := (replacement (E := ℝ) ε L he hl 0 loss (by intro i hi; omega)).2
    (by intro i hi; omega) 0
  simpa only [guarantee,norm_zero,mul_zero,zero_mul,zero_add] using h

#print axioms BanditRL.OnlineKTRate.replacement
#print axioms bracket
end Tests.OnlineKTRateCanary

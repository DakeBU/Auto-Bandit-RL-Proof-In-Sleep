import BanditRLProof.RL.Countdown
open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL
open BanditRLProof.DiscountedRL.HistoryCoverage
noncomputable section
open BanditRLProof.DiscountedRL.Countdown
namespace Tests.CountdownCanary

theorem exit_transient : transient (initial,true) := by
  exact ⟨by decide,by decide⟩

theorem exact_exit :
    (visits step (Measure.dirac initial) (99/100) (fixedRule (fun _ => true))).real
      {(initial,true)} = 1/100 := by
  refine le_antisymm (coverage.1 _ _ exit_transient) ?_
  exact le_trans (by norm_num : (1:ℝ)/100 ≤ 1-99/100)
    (first_mass step (by norm_num) (by norm_num) initial (fun _ => true))

theorem necessary {C : ℝ} (hc : covers step (Measure.dirac initial) (99/100) logging C) :
    2301/100 ≤ C := by
  have h := hc.2 (fixedRule (fun _ => true)) (initial,true)
  rw [exact_exit,(mass.2 _).1 exit_transient] at h
  linarith

theorem stuck :
    topV step gain (99/100) initial -
    historyV step (fixedRule (fun _ => false)) gain (99/100) initial = 100 := by
  rw [loss.2.1,loss.2.2 _ rfl,sub_zero]
end Tests.CountdownCanary

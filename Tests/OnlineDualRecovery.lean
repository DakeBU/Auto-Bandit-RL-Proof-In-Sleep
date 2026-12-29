import BanditRLProof.OnlineDualRecovery
import Tests.OnlineDualRegularity

open BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineConvex

namespace Tests.OnlineDualRecoveryCanary

theorem infinite_comparison (u : ℝ) :
    let f := extendedIndicator ({0} : Set ℝ)
    f 0 + ((inner ℝ u (1-0) + 2/2 * ‖(1:ℝ)-0‖^2 : ℝ) : EReal) ≤ f 1 := by
  intro f
  obtain ⟨hf,hc,hv,hs,_⟩ := OnlineFenchelTiltCanary.pinned_data 2
  have hp : normLaw (fun z : ℝ => ‖z‖) :=
    ⟨norm_nonneg,fun _ => norm_eq_zero,fun a z => norm_smul a z,norm_add_le⟩
  exact recover_quadratic hp f 2 hf hc hv (by norm_num) ⟨0,0,hs 0⟩
    (OnlineDualRegularityCanary.pinned_finite_smooth 2 (by norm_num)) 0 u (hs u) 1

theorem recover_all_slopes (μ : ℝ) (hm : 0 < μ) :
    quadraticSupports (fun x => ‖x‖) (extendedIndicator ({0} : Set ℝ)) μ := by
  obtain ⟨hf,hc,hv,hs,_⟩ := OnlineFenchelTiltCanary.pinned_data μ
  have hp : normLaw (fun z : ℝ => ‖z‖) :=
    ⟨norm_nonneg,fun _ => norm_eq_zero,fun a z => norm_smul a z,norm_add_le⟩
  exact recover_quadratic hp _ μ hf hc hv hm ⟨0,0,hs 0⟩
    (OnlineDualRegularityCanary.pinned_finite_smooth μ hm)

end Tests.OnlineDualRecoveryCanary

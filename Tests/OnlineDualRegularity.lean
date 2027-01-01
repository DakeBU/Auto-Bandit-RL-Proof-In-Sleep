import BanditRLProof.OnlineDualRegularity
import Tests.OnlineFenchelTilt

open BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineConvex

namespace Tests.OnlineDualRegularityCanary

theorem pinned_gradient (u : ℝ) :
    let f := extendedIndicator ({0} : Set ℝ)
    HasGradientAt (fun v => (fenchelConjugate f v).toReal) 0 u := by
  intro f
  obtain ⟨hf,hc,hv,hs,hq⟩ := OnlineFenchelTiltCanary.pinned_data 2
  have hp : normLaw (fun z : ℝ => ‖z‖) :=
    ⟨norm_nonneg,fun _ => norm_eq_zero,fun a z => norm_smul a z,norm_add_le⟩
  exact ((dual_regularity hp f 2 hf hc hv (by norm_num) ⟨0,0,hs 0⟩ hq).2 u 0).mp (hs u)

theorem pinned_finite_smooth (μ : ℝ) (hm : 0 < μ) :
    smoothConjugate (fun z => ‖z‖) (extendedIndicator ({0} : Set ℝ)) μ := by
  obtain ⟨hf,hc,hv,hs,hq⟩ := OnlineFenchelTiltCanary.pinned_data μ
  have hp : normLaw (fun z : ℝ => ‖z‖) :=
    ⟨norm_nonneg,fun _ => norm_eq_zero,fun a z => norm_smul a z,norm_add_le⟩
  exact (dual_regularity hp _ μ hf hc hv hm ⟨0,0,hs 0⟩ hq).1

end Tests.OnlineDualRegularityCanary

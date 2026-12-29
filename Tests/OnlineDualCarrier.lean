import BanditRLProof.OnlineDualCarrier
import Tests.OnlineDualRegularity

open BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineConvex

namespace Tests.OnlineDualCarrierCanary

theorem singleton_domain (μ : ℝ) (hm : 0 < μ) :
    supportCurvature (fun x => ‖x‖) (extendedIndicator ({0} : Set ℝ)) μ := by
  let f := extendedIndicator ({0} : Set ℝ)
  obtain ⟨hf,hc,hv,hs,_⟩ := OnlineFenchelTiltCanary.pinned_data μ
  have hp : normLaw (fun z : ℝ => ‖z‖) :=
    ⟨norm_nonneg,fun _ => norm_eq_zero,fun a z => norm_smul a z,norm_add_le⟩
  have he : {x | (SourceSubdifferential f x).Nonempty} = {0} := by
    ext x
    constructor
    · rintro ⟨u,hu⟩
      have hx := subgradient_point_finite f hf x u hu
      rwa [show effectiveDomain f = {0} from effectiveDomain_indicator _] at hx
    · rintro (rfl : x = 0)
      exact ⟨0,hs 0⟩
  exact (curvature_duality hp f μ hf hc hv hm ⟨0,0,hs 0⟩).mpr
    ⟨by rw [he]; exact convex_singleton _,OnlineDualRegularityCanary.pinned_finite_smooth μ hm⟩

theorem approximation (ε : ℝ) (he : 0 < ε) :
    let f := extendedIndicator ({0} : Set ℝ)
    ∃ x, (SourceSubdifferential f x).Nonempty ∧ dist x 0 ≤ ε ∧ f x ≤ f 0 := by
  intro f
  obtain ⟨hf,hc,hv,_⟩ := OnlineFenchelTiltCanary.pinned_data 1
  exact nearby_support hf hc hv (show f 0 = ((0:ℝ):EReal) by simp [f,extendedIndicator]) he

end Tests.OnlineDualCarrierCanary

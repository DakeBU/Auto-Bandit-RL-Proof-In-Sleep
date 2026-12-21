import BanditRLProof.OnlineFenchelTilt

open BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineConvex

namespace Tests.OnlineFenchelTiltCanary

theorem pinned_data (μ : ℝ) :
    let f := extendedIndicator ({0} : Set ℝ)
    SourceProper f ∧ SourceClosed f ∧ IsConvexExtended f ∧
    (∀ u, u ∈ SourceSubdifferential f 0) ∧
    quadraticSupports (fun x => ‖x‖) f μ := by
  intro f
  have hf : SourceProper f := (sourceProper_indicator_iff _).mpr (Set.singleton_nonempty _)
  refine ⟨hf,(sourceClosed_indicator_iff _).mpr isClosed_singleton,
    (convex_indicator_iff _).mpr (convex_singleton _),?_,?_⟩
  · intro u y
    by_cases hy : y = 0
    · subst y
      simp
    · simp [f,extendedIndicator,hy]
  · intro x u hu y
    have hx := subgradient_point_finite f hf x u hu
    rw [show effectiveDomain f = {0} from effectiveDomain_indicator _] at hx
    have he : x = 0 := hx
    subst x
    by_cases hy : y = 0
    · subst y
      simp
    · simp [f,extendedIndicator,hy]

theorem pinned_optimum (u : ℝ) :
    let f := extendedIndicator ({0} : Set ℝ)
    ∃! x, (inner ℝ u x : EReal) - f x = fenchelConjugate f u := by
  intro f
  obtain ⟨hf,hc,hv,hs,hq⟩ := pinned_data 2
  have hp : normLaw (fun z : ℝ => ‖z‖) :=
    ⟨norm_nonneg,fun _ => norm_eq_zero,fun a z => norm_smul a z,norm_add_le⟩
  exact (tilted_maximum hp f 2 hf hc hv (by norm_num) ⟨0,0,hs 0⟩ hq u).2

end Tests.OnlineFenchelTiltCanary

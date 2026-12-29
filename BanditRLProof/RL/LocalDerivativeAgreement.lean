import BanditRLProof.RL.ChainOpenRows

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
At a closure point of an open set, smooth functions agreeing on nearby points of the set have equal iterated Fréchet derivatives.
-/

open Filter Topology Finset MeasureTheory ProbabilityTheory
open BanditRLProof.DiscountedRL
open scoped ContDiff
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem smooth_jet_from_dense_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S U : Set E} (hU : IsOpen U) (hs : U ⊆ S) (x : E) (hx : x ∈ closure U)
    (f g : E → ℝ) (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (he : ∀ᶠ y in 𝓝 x, y ∈ S → f y = g y) (m : ℕ) :
    iteratedFDeriv ℝ m f x = iteratedFDeriv ℝ m g x := by
  have hm : (m : WithTop ℕ∞) ≤ ∞ := by
    exact_mod_cast WithTop.coe_le_coe.mpr (le_top (a := (m : ℕ∞)))
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hx
  have h₁ := (hf.continuousAt_iteratedFDeriv hm).continuousWithinAt (s := U)
  have h₂ := (hg.continuousAt_iteratedFDeriv hm).continuousWithinAt (s := U)
  apply tendsto_nhds_unique_of_eventuallyEq h₁ h₂
  filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_eventually_nhds.mpr he),
      self_mem_nhdsWithin] with y hy hu
  have hv : f =ᶠ[𝓝 y] g := by
    filter_upwards [hy,hU.mem_nhds hu] with z hz hzu
    exact hz (hs hzu)
  exact (Filter.EventuallyEq.iteratedFDeriv ℝ hv m).eq_of_nhds

end BanditRLProof.PolicyGradient

import BanditRLProof.OnlineSmallRegret
import BanditRLProof.OnlineHinge
import BanditRLProof.OnlineConvexExamples
import BanditRLProof.OnlineSubgradientDifferentiability
import BanditRLProof.RL.GradientSmooth
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Section 4.2.3 and Example 4.31 with the observation before Example 4.28, pp. 43–45.
Lift the global infimum and identify all supporting vectors using differentiability. The smoothness argument works for any fixed norm law.
-/

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineAdaptiveOSD
noncomputable section
namespace BanditRL.OnlineSmallLoss

theorem lifted_infimum {E : Type*} [Nonempty E] (f : E → ℝ)
    (hb : BddBelow (Set.range f)) :
    (⨅ x, (f x : EReal)) = (sInf (Set.range f) : ℝ) := by
  let F : E → EReal := fun x => (f x : EReal)
  have hp : SourceProper F := ⟨fun _ => EReal.coe_ne_bot _, Classical.arbitrary E, _, rfl⟩
  obtain ⟨b, hl⟩ := hb
  have lo : ∀ x, (b : EReal) ≤ F x :=
    fun x => EReal.coe_le_coe_iff.mpr (hl ⟨x, rfl⟩)
  have he := finite_floor F hp ⟨b, lo⟩
  refine le_antisymm ?_ (le_iInf fun x =>
    EReal.coe_le_coe_iff.mpr (csInf_le ⟨b, hl⟩ (Set.mem_range_self x)))
  change (⨅ x, F x) ≤ _
  rw [← he]
  apply EReal.coe_le_coe_iff.mpr
  refine le_csInf (Set.range_nonempty f) ?_
  rintro _ ⟨x, rfl⟩
  apply EReal.coe_le_coe_iff.mp
  rw [he]
  exact iInf_le F x

theorem smooth_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (p f : E → ℝ) (s : ℝ) (hp : normLaw p) (hc : ConvexOn ℝ univ f)
    (hb : BddBelow (Set.range f)) (hs : smoothRelative p f univ s) :
    SelfBoundedOn p (fun x => (f x : EReal)) univ s := by
  obtain ⟨W, ho, hi, hd⟩ := hs.2.1
  have hdiff : Differentiable ℝ f := fun x =>
    hd.differentiableAt (ho.mem_nhds (hi (mem_univ x)))
  have hsub (x : E) : SourceSubdifferential (fun y => (f y : EReal)) x =
      {gradient f x} :=
    theorem_2_22_gradient _ ((convexExtended_coe_iff f).mpr hc) x ⟨_,rfl⟩
      f Filter.EventuallyEq.rfl (hdiff x)
  obtain ⟨b, hl⟩ := hb
  refine ⟨hp, ⟨fun _ => EReal.coe_ne_bot _, 0, _, rfl⟩,
    ⟨b, fun x => EReal.coe_le_coe_iff.mpr (hl ⟨x,rfl⟩)⟩, ?_, ?_⟩
  · intro x _
    rw [hsub]
    exact Set.singleton_nonempty _
  intro x _ g hg
  rw [hsub, mem_singleton_iff] at hg
  have he : (fun u => inner ℝ (gradient f x) u) = ⇑(fderiv ℝ f x) := by
    funext u
    rw [gradient, ← InnerProductSpace.toDual_apply_apply,
      (InnerProductSpace.toDual ℝ E).apply_symm_apply]
  rw [hg, dualSize, he, lifted_infimum f ⟨b,hl⟩, EReal.toReal_coe, EReal.toReal_coe]
  exact smooth_gradient hp hs ⟨b,hl⟩ x

end BanditRL.OnlineSmallLoss

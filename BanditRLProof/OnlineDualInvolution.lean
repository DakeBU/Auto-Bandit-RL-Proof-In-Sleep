import BanditRLProof.OnlineConvexExamples
import BanditRLProof.OnlineFenchelContact
import BanditRLProof.OnlineFenchelNorm
import BanditRLProof.OnlineSubgradientInterior

/-!
Orabona, arXiv 1912.13213v10, pp. 41–42 and 73–74. Supporting the given norm yields an attaining dual functional.
The double dual recovers the original norm in every finite dimension.
-/

open BanditRL.OnlineLearning.GroupNorm

noncomputable section

namespace BanditRL.OnlineConvex

theorem normLaw_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : E → ℝ} (hp : normLaw p) : ConvexOn ℝ Set.univ p := by
  refine ⟨convex_univ,?_⟩
  intro y _ z _ a b ha hb _
  apply (hp.2.2.2 _ _).trans
  rw [hp.2.2.1,hp.2.2.1,abs_of_nonneg ha,abs_of_nonneg hb,smul_eq_mul,smul_eq_mul]

theorem dual_involution :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p : E → ℝ}, normLaw p → ∀ x, dualSize (dualSize p) x = p x := by
  intro E inst ip fd p hp x
  have hd := dual_bounds (dual_norm_law hp) x
  apply le_antisymm
  · obtain ⟨y,hy,he⟩ := hd.1
    rw [← he,real_inner_comm]
    exact (le_abs_self _).trans (((dual_bounds hp y).2.2 x).trans
      (mul_le_of_le_one_left (hp.1 x) hy))
  let f : E → EReal := fun z => (p z : EReal)
  have hf : SourceProper f := ⟨fun _ => EReal.coe_ne_bot _,0,p 0,rfl⟩
  have hv : IsConvexExtended f := (convexExtended_coe_iff p).mpr (normLaw_convex hp)
  have hx : x ∈ interior (effectiveDomain f) := by simp [effectiveDomain,f]
  obtain ⟨u,hu⟩ := subgradient_exists_of_domain_interior f hf hv x hx
  have hc := (fenchel_contact f hf x u).2
  have he := hc.2.mp (hc.1.mp hu)
  unfold f at he
  rw [norm_conjugate hp] at he
  split_ifs at he with h
  · rw [add_zero,EReal.coe_eq_coe_iff,real_inner_comm] at he
    exact he.le.trans ((le_abs_self _).trans ((hd.2.2 u).trans
      (mul_le_of_le_one_right hd.2.1 h)))
  · rw [EReal.coe_add_top] at he
    exact (EReal.coe_ne_top _ he.symm).elim

end BanditRL.OnlineConvex

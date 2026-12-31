import BanditRLProof.OnlineProximalLeader
import BanditRLProof.OnlineSubgradientInterior
import BanditRLProof.OnlineGradientDescent
import BanditRLProof.OnlineStrongAttainment
import BanditRLProof.OnlineFenchelMinimum
import BanditRLProof.OnlineNormalCone

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 119, Equation (7.8) and its immediate consequences.
Keep all infinite values of the loss when adding the squared distance and prove closedness and unit curvature.
-/

open Set BanditRL.OnlineConvex BanditRL.OnlineGradientDescent
open BanditRL.OnlineLearning.Leader (distance_curvature)

noncomputable section

namespace BanditRL.OnlineConvex

def proxCost {E : Type*} [NormedAddCommGroup E] (f : E → EReal) (η : ℝ) (v x : E) : EReal :=
  (η : EReal) * f x + ((‖x-v‖^2 / 2 : ℝ) : EReal)

theorem prox_finite {E : Type*} [NormedAddCommGroup E] (f : E → EReal) (hf : SourceProper f)
    (η : ℝ) (v x : E) (hx : x ∈ effectiveDomain f) :
    proxCost f η v x = ((η * (f x).toReal + ‖x-v‖^2 / 2 : ℝ) : EReal) := by
  rw [proxCost,EReal.coe_add,EReal.coe_mul,EReal.coe_toReal (ne_of_lt hx) (hf.1 x)]

theorem prox_domain {E : Type*} [NormedAddCommGroup E] (f : E → EReal) (hf : SourceProper f)
    {η : ℝ} (hη : 0 < η) (v : E) :
    SourceProper (proxCost f η v) ∧ effectiveDomain (proxCost f η v) = effectiveDomain f := by
  have htop (x : E) (hx : x ∉ effectiveDomain f) : proxCost f η v x = ⊤ := by
    have h : f x = ⊤ := top_unique (le_of_not_gt hx)
    rw [proxCost,h,EReal.coe_mul_top_of_pos hη,EReal.top_add_coe]
  constructor
  · constructor
    · intro x
      by_cases hx : x ∈ effectiveDomain f
      · rw [prox_finite f hf η v x hx]
        exact EReal.coe_ne_bot _
      rw [htop x hx]
      exact top_ne_bot
    obtain ⟨x,r,hr⟩ := hf.2
    exact ⟨x,_,prox_finite f hf η v x (show f x < ⊤ from hr.symm ▸ EReal.coe_lt_top r)⟩
  ext x
  change proxCost f η v x < ⊤ ↔ x ∈ effectiveDomain f
  by_cases hx : x ∈ effectiveDomain f
  · rw [prox_finite f hf η v x hx]
    exact iff_of_true (EReal.coe_lt_top _) hx
  rw [htop x hx]
  exact iff_of_false (lt_irrefl _) hx

theorem prox_closed {E : Type*} [NormedAddCommGroup E] (f : E → EReal) (hf : SourceProper f)
    (hc : SourceClosed f) {η : ℝ} (hη : 0 < η) (v : E) :
    SourceClosed (proxCost f η v) := by
  intro r
  let t (x : E) := (r - ‖x-v‖^2 / 2) / η
  have hcont : Continuous (fun x => (x,(t x : EReal))) := by
    exact continuous_id.prodMk (continuous_coe_real_ereal.comp (show Continuous t by unfold t; fun_prop))
  have he : {x | proxCost f η v x ≤ (r:EReal)} =
      (fun x => (x,(t x : EReal))) ⁻¹' {y : E × EReal | f y.1 ≤ y.2} := by
    ext x
    change proxCost f η v x ≤ (r:EReal) ↔ f x ≤ (t x : EReal)
    by_cases hx : x ∈ effectiveDomain f
    · rw [prox_finite f hf η v x hx,← EReal.coe_toReal (ne_of_lt hx) (hf.1 x),
        EReal.coe_le_coe_iff,EReal.coe_le_coe_iff,EReal.toReal_coe]
      unfold t
      rw [le_div_iff₀ hη,mul_comm _ η]
      constructor <;> intro h <;> linarith
    have h : f x = ⊤ := top_unique (le_of_not_gt hx)
    rw [proxCost,h,EReal.coe_mul_top_of_pos hη,EReal.top_add_coe]
    exact iff_of_false (not_le_of_gt (EReal.coe_lt_top _)) (not_le_of_gt (EReal.coe_lt_top _))
  rw [he]
  exact ((sourceClosed_iff_lowerSemicontinuous f).mp hc).isClosed_epigraph.preimage hcont

theorem prox_shape {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (hf : SourceProper f) (hv : IsConvexExtended f) {η : ℝ} (hη : 0 < η) (v : E) :
    IsConvexExtended (proxCost f η v) ∧ curvature (proxCost f η v) (effectiveDomain f) 1 := by
  obtain ⟨hp,hd⟩ := prox_domain f hf hη v
  have hcv := (convexExtended_iff_toReal f hf.1).mp hv
  have hstrong : StrongConvexOn (effectiveDomain f) 1
      (fun z => η * (f z).toReal + ‖z-v‖^2 / 2) := by
    refine ⟨hcv.1,?_⟩
    intro x hx y hy a b ha hb hab
    have h₁ := hcv.2 hx hy ha hb hab
    have h₂ := (distance_curvature hcv.1 v).2 hx hy ha hb hab
    simp only [smul_eq_mul] at h₁ h₂ ⊢
    rw [norm_sub_rev v _,norm_sub_rev v x,norm_sub_rev v y] at h₂
    linarith only [mul_le_mul_of_nonneg_left h₁ hη.le,h₂]
  constructor
  · rw [convexExtended_iff_toReal _ hp.1,hd]
    have hcv' := (hstrong.strictConvexOn one_pos).convexOn
    refine ⟨hcv.1,?_⟩
    intro x hx y hy a b ha hb hab
    have hz := hcv.1 hx hy ha hb hab
    dsimp only
    rw [prox_finite f hf η v _ hz,prox_finite f hf η v x hx,prox_finite f hf η v y hy]
    simpa only [EReal.toReal_coe] using hcv'.2 hx hy ha hb hab
  refine ⟨hcv.1,?_⟩
  intro x hx y hy a ha hb
  have hz := hcv.1 hx hy ha.le (sub_nonneg.mpr hb.le) (by ring)
  have h := hstrong.2 hx hy ha.le (sub_nonneg.mpr hb.le) (by ring)
  rw [prox_finite f hf η v _ hz,prox_finite f hf η v x hx,prox_finite f hf η v y hy,
    ← EReal.coe_mul,← EReal.coe_mul,← EReal.coe_add,← EReal.coe_sub,EReal.coe_le_coe_iff]
  simpa only [smul_eq_mul,mul_assoc,mul_left_comm,mul_comm] using h

end BanditRL.OnlineConvex

import BanditRLProof.OnlineHessianCurvature

/-!
Francesco Orabona, arXiv 1912.13213v10, Definition 4.1, Theorem 4.3 and Theorem 4.6, pp. 34–36.
Theorem 4.6 on a common nonempty comparison set. The sum is proper there, with the sum of the stated moduli. Extend the rule to a finite family.
-/

open BanditRL.OnlineBregman BanditRL.OnlineLearning.GroupNorm
open Set
noncomputable section
namespace BanditRL.OnlineConvex

theorem theorem_4_6 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E → ℝ} {f g : E → EReal} {V : Set E} {μ ν : ℝ}
    (hn : V.Nonempty) (hf : normCurvature p f V μ) (hg : normCurvature p g V ν) :
    normCurvature p (fun x => f x + g x) V (μ+ν) := by
  obtain ⟨hp,hfp,hm,hfd,hv,hs⟩ := hf
  obtain ⟨_,hgp,hν,hgd,_,ht⟩ := hg
  have ef (x : E) (hx : x ∈ V) : ((f x).toReal : EReal) = f x :=
    EReal.coe_toReal (hfd hx).ne (hfp.1 x)
  have eg (x : E) (hx : x ∈ V) : ((g x).toReal : EReal) = g x :=
    EReal.coe_toReal (hgd hx).ne (hgp.1 x)
  have es (x : E) (hx : x ∈ V) :
      f x + g x = (((f x).toReal + (g x).toReal : ℝ) : EReal) := by
    rw [EReal.coe_add,ef x hx,eg x hx]
  have hproper : SourceProper (fun x => f x + g x) := by
    obtain ⟨z,hz⟩ := hn
    exact ⟨fun x => EReal.add_ne_bot_iff.mpr ⟨hfp.1 x,hgp.1 x⟩,z,_,es z hz⟩
  have hdom : V ⊆ effectiveDomain (fun x => f x + g x) := by
    intro x hx
    change f x + g x < ⊤
    rw [es x hx]
    exact EReal.coe_lt_top _
  apply (curvature_real_iff hp hproper (add_nonneg hm hν) hdom hv).mpr
  intro x hx y hy a ha hb
  have hz := hv hx hy ha.le (sub_nonneg.mpr hb.le) (by ring)
  have h₁ := hs x hx y hy a ha hb
  have h₂ := ht x hx y hy a ha hb
  rw [← ef _ hz,← ef x hx,← ef y hy] at h₁
  rw [← eg _ hz,← eg x hx,← eg y hy] at h₂
  norm_cast at h₁ h₂
  rw [es _ hz,es x hx,es y hy,EReal.toReal_coe,EReal.toReal_coe,EReal.toReal_coe]
  linarith only [h₁,h₂]

theorem finite_sum_curvature {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {p : E → ℝ} {V : Set E} (hp : normLaw p) (hn : V.Nonempty) (hv : Convex ℝ V)
    (s : Finset ι) (f : ι → E → EReal) (μ : ι → ℝ)
    (hf : ∀ i ∈ s, normCurvature p (f i) V (μ i)) :
    normCurvature p (fun x => ∑ i ∈ s, f i x) V (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : SourceProper (fun _ : E => (0 : EReal)) :=
      ⟨fun _ => by simp, 0,0,by simp⟩
    have hd : V ⊆ effectiveDomain (fun _ : E => (0 : EReal)) := fun _ _ => by
      change (0 : EReal) < ⊤
      simp
    apply (curvature_real_iff hp h0 le_rfl hd hv).mpr
    simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact theorem_4_6 hn (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end BanditRL.OnlineConvex

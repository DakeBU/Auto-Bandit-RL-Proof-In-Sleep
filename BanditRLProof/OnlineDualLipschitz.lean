import BanditRLProof.OnlineDualSize
import BanditRLProof.OnlineLipschitzSubgradient

/-!
Orabona, arXiv 1912.13213v10, Theorem 4.21, p. 42. The Lipschitz constant is nonnegative, as used in the proof.
The chosen norm can differ from the one inducing the ambient inner product.
-/

open BanditRL.OnlineLearning.GroupNorm

noncomputable section

namespace BanditRL.OnlineConvex

theorem support_difference {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → EReal} (hf : SourceProper f) {x y g : E}
    (hx : x ∈ interior (effectiveDomain f)) (hy : y ∈ interior (effectiveDomain f))
    (hg : g ∈ SourceSubdifferential f x) :
    inner ℝ g (y-x) ≤ (f y).toReal - (f x).toReal := by
  have h := hg y
  have hx' : x ∈ effectiveDomain f := interior_subset hx
  have hy' : y ∈ effectiveDomain f := interior_subset hy
  rw [← EReal.coe_toReal (ne_of_lt hx') (hf.1 x),
      ← EReal.coe_toReal (ne_of_lt hy') (hf.1 y),
      ← EReal.coe_add,EReal.coe_le_coe_iff] at h
  linarith

theorem dual_lipschitz :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p : E → ℝ}, normLaw p → ∀ f : E → EReal, SourceProper f → IsConvexExtended f →
    ∀ L : ℝ, 0 ≤ L →
    let V := interior (effectiveDomain f)
    ((∀ x ∈ V, ∃ a : ℝ, f x = (a : EReal)) ∧
      ∀ x ∈ V, ∀ y ∈ V, |(f x).toReal - (f y).toReal| ≤ L * p (x-y)) ↔
      ∀ x ∈ V, ∀ g ∈ SourceSubdifferential f x, dualSize p g ≤ L := by
  intro E inst ip fd p hp f hf hc L hl V
  constructor
  · rintro ⟨_,lip⟩ x hx g hg
    obtain ⟨v,hv,he⟩ := (dual_bounds hp g).1
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
    let t := r / (‖v‖ + 1)
    have ht : 0 < t := div_pos hr (by positivity)
    have heq : t * (‖v‖ + 1) = r := div_mul_cancel₀ _ (by positivity)
    let y := x + t • v
    have hd : y - x = t • v := add_sub_cancel_left _ _
    have hy : y ∈ V := by
      apply hball
      rw [Metric.mem_ball,dist_eq_norm,hd,norm_smul,Real.norm_of_nonneg ht.le]
      linarith
    have h := (support_difference hf hx hy hg).trans
      ((le_abs_self _).trans (lip y hy x hx))
    rw [hd,real_inner_smul_right,he,hp.2.2.1,abs_of_pos ht] at h
    apply le_of_mul_le_mul_left _ ht
    apply h.trans
    rw [← mul_assoc,mul_comm L t]
    exact mul_le_of_le_one_right (mul_nonneg ht.le hl) hv
  · intro hb
    have upper (x : E) (hx : x ∈ V) (y : E) (hy : y ∈ V) :
        (f x).toReal - (f y).toReal ≤ L * p (x-y) := by
      obtain ⟨g,hg⟩ := subgradient_exists_of_domain_interior f hf hc x hx
      have h := support_difference hf hx hy hg
      rw [← neg_sub x y,inner_neg_right] at h
      have h1 : (f x).toReal - (f y).toReal ≤ inner ℝ g (x-y) := by linarith
      exact (h1.trans (le_abs_self _)).trans (((dual_bounds hp g).2.2 _).trans
        (mul_le_mul_of_nonneg_right (hb x hx g hg) (hp.1 _)))
    refine ⟨?_,?_⟩
    · intro x hx
      have hx' : x ∈ effectiveDomain f := interior_subset hx
      exact ⟨(f x).toReal,(EReal.coe_toReal (ne_of_lt hx') (hf.1 x)).symm⟩
    · intro x hx y hy
      have h := upper y hy x hx
      rw [← neg_sub x y,← neg_one_smul ℝ (x-y),hp.2.2.1,abs_neg,abs_one,one_mul] at h
      exact abs_le.mpr ⟨by linarith,upper x hx y hy⟩

end BanditRL.OnlineConvex

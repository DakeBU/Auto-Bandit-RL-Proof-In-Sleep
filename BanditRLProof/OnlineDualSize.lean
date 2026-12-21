import BanditRLProof.OnlineGroupedDual
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
Orabona, arXiv 1912.13213v10, Example 4.17 and Lemma 4.20, pp. 41–42. The dual is a norm. A prescribed positive
radius requires a nontrivial space. Zero radius always works.
-/

open BanditRL.OnlineLearning.GroupNorm

noncomputable section

namespace BanditRL.OnlineConvex

/-- Definition 4.15 as signed support of the supplied norm ball at the inner product with u. -/
def dualSize {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : E → ℝ) (u : E) : ℝ := supportValue p (fun x => inner ℝ u x)

theorem dual_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : E → ℝ} (hp : normLaw p) (u : E) :
    (∃ x, p x ≤ 1 ∧ inner ℝ u x = dualSize p u) ∧ 0 ≤ dualSize p u ∧
    ∀ x, |inner ℝ u x| ≤ dualSize p u * p x := by
  obtain ⟨⟨v,hv,he⟩,h⟩ := support_attained hp (innerₗ E u)
  change inner ℝ u v = dualSize p u at he
  change ∀ x, inner ℝ u x ≤ p x * dualSize p u at h
  have bound (x : E) : |inner ℝ u x| ≤ dualSize p u * p x := by
    have hn := h ((-1:ℝ) • x)
    rw [real_inner_smul_right,hp.2.2.1,abs_neg,abs_one,one_mul] at hn
    rw [mul_comm]
    exact abs_le.mpr ⟨by linarith,h x⟩
  refine ⟨⟨v,hv,he⟩,?_,bound⟩
  by_cases hu : u = 0
  · rw [← he,hu,inner_zero_left]
  · have hpos : 0 < p u := (hp.1 _).lt_of_ne (Ne.symm (mt (hp.2.1 _).mp hu))
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (bound u)) hpos

theorem dual_norm_law :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p : E → ℝ}, normLaw p → normLaw (dualSize p) := by
  intro E inst ip fd p hp
  have hn (u : E) := (dual_bounds hp u).2.1
  have cap (u x : E) (hx : p x ≤ 1) : |inner ℝ u x| ≤ dualSize p u :=
    ((dual_bounds hp u).2.2 x).trans (mul_le_of_le_one_right (hn u) hx)
  refine ⟨hn,?_,?_,?_⟩
  · intro u
    constructor
    · intro hu
      by_contra hne
      have h := (dual_bounds hp u).2.2 u
      rw [hu,zero_mul] at h
      exact (real_inner_self_pos.mpr hne).not_ge ((le_abs_self _).trans h)
    · rintro rfl
      obtain ⟨x,_,he⟩ := (dual_bounds hp (0:E)).1
      exact he.symm.trans (inner_zero_left _)
  · intro a u
    obtain ⟨x,hx,he⟩ := (dual_bounds hp (a • u)).1
    obtain ⟨y,hy,hf⟩ := (dual_bounds hp u).1
    apply le_antisymm
    · rw [← he,real_inner_smul_left]
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (cap u x hx) (abs_nonneg _)
    · have h := cap (a • u) y hy
      rw [real_inner_smul_left,hf,abs_mul,abs_of_nonneg (hn u)] at h
      exact h
  · intro u v
    obtain ⟨x,hx,he⟩ := (dual_bounds hp (u+v)).1
    rw [← he,inner_add_left]
    exact add_le_add ((le_abs_self _).trans (cap u x hx)) ((le_abs_self _).trans (cap v x hx))

theorem euclidean_dual :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (u : E), dualSize (fun x => ‖x‖) u = ‖u‖ := by
  intro E inst ip fd u
  have hp : normLaw (fun x : E => ‖x‖) :=
    ⟨norm_nonneg,fun _ => norm_eq_zero,fun a x => norm_smul a x,norm_add_le⟩
  obtain ⟨⟨v,hv,he⟩,hn,h⟩ := dual_bounds hp u
  apply le_antisymm
  · rw [← he]
    exact (real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg u) hv)
  · by_cases hu : u = 0
    · simpa only [hu,norm_zero] using hn
    have q := (le_abs_self _).trans (h u)
    rw [real_inner_self_eq_norm_mul_norm] at q
    exact le_of_mul_le_mul_right q (norm_pos_iff.mpr hu)

theorem prescribed_radius :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p : E → ℝ}, normLaw p → ∀ (u : E) (a : ℝ), 0 ≤ a →
    ((∃ x, p x = a ∧ inner ℝ u x = dualSize p u * p x) ↔ a = 0 ∨ Nontrivial E) := by
  intro E inst ip fd p hp u a ha
  constructor
  · rintro ⟨x,hx,_⟩
    by_cases h : x = 0
    · exact Or.inl (hx.symm.trans ((hp.2.1 x).mpr h))
    · exact Or.inr ⟨⟨x,0,h⟩⟩
  · rintro (rfl|hnt)
    · exact ⟨0,(hp.2.1 0).mpr rfl,by rw [inner_zero_right,(hp.2.1 0).mpr rfl,mul_zero]⟩
    letI : Nontrivial E := hnt
    have unit : ∃ v, p v = 1 ∧ inner ℝ u v = dualSize p u := by
      by_cases hu : u = 0
      · obtain ⟨y,hy⟩ := exists_ne (0:E)
        have hpy := (hp.1 y).lt_of_ne (Ne.symm (mt (hp.2.1 y).mp hy))
        refine ⟨(p y)⁻¹ • y,?_,?_⟩
        · rw [hp.2.2.1,abs_of_pos (inv_pos.mpr hpy),inv_mul_cancel₀ hpy.ne']
        · rw [hu,inner_zero_left,((dual_norm_law hp).2.1 0).mpr rfl]
      obtain ⟨⟨v,hv,he⟩,hn,h⟩ := dual_bounds hp u
      have hpos := hn.lt_of_ne (Ne.symm (mt ((dual_norm_law hp).2.1 u).mp hu))
      have h1 := (le_abs_self _).trans (h v)
      rw [he] at h1
      exact ⟨v,le_antisymm hv (le_of_mul_le_mul_left (by rwa [mul_one]) hpos),he⟩
    obtain ⟨v,hv,he⟩ := unit
    have hs : p (a • v) = a := by rw [hp.2.2.1,abs_of_nonneg ha,hv,mul_one]
    exact ⟨a • v,hs,by rw [hs,real_inner_smul_right,he,mul_comm]⟩

end BanditRL.OnlineConvex

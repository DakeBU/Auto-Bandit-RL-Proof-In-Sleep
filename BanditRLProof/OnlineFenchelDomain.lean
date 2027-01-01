import BanditRLProof.OnlineFenchelContact
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
Orabona, arXiv 1912.13213v10, Corollary 6.15 and Example 6.16, p. 70. At zero the exponential conjugate has a
finite value even though the supremum is unattained.
-/

noncomputable section

namespace BanditRL.OnlineConvex

theorem fenchel_domain :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : E → EReal),
    SourceProper f → (⋃ x, SourceSubdifferential f x) ⊆ effectiveDomain (fenchelConjugate f) := by
  intro E inst ip f hf u hu
  obtain ⟨x,hx⟩ := Set.mem_iUnion.mp hu
  have h := fenchel_contact f hf x u
  have eq := h.2.2.mp (h.2.1.mp hx)
  change fenchelConjugate f u < ⊤
  apply lt_top_iff_ne_top.mpr
  intro ht
  rw [ht,add_comm,EReal.top_add_of_ne_bot (hf.1 x)] at eq
  exact (EReal.coe_ne_top _) eq.symm

theorem exp_strict_peak (u : ℝ) (hu : 0 < u) (x : ℝ) (hx : x ≠ Real.log u) :
    x*u - Real.exp x < u * Real.log u - u := by
  have h := Real.add_one_lt_exp (sub_ne_zero.mpr hx)
  rw [Real.exp_sub,Real.exp_log hu,lt_div_iff₀ hu] at h
  linarith

theorem exp_conjugate :
  let f : ℝ → EReal := fun x => Real.exp x
  (∀ u : ℝ, fenchelConjugate f u =
    if 0 < u then ((u * Real.log u - u : ℝ) : EReal) else if u = 0 then 0 else ⊤) ∧
  (∀ u : ℝ, 0 < u → ∀ x : ℝ,
    (∀ y : ℝ, y*u - Real.exp y ≤ x*u - Real.exp x) ↔ x = Real.log u) ∧
  0 ∈ effectiveDomain (fenchelConjugate f) ∧
  (∀ x : ℝ, 0 ∉ SourceSubdifferential f x ∧ deriv Real.exp x ≠ 0) ∧
  (⋃ x, SourceSubdifferential f x) ⊂ effectiveDomain (fenchelConjugate f) := by
  intro f
  have hp : SourceProper f :=
    ⟨fun x => EReal.coe_ne_bot _,0,Real.exp 0,rfl⟩
  have pair (u x : ℝ) : (inner ℝ u x : EReal) - f x = ((x*u-Real.exp x : ℝ) : EReal) := by
    have hi : inner ℝ u x = u * x := RCLike.inner_apply' u x
    rw [hi, EReal.coe_sub, mul_comm x u]
  have minor (u x : ℝ) : ((x*u-Real.exp x : ℝ) : EReal) ≤ fenchelConjugate f u :=
    (pair u x).symm.le.trans (le_iSup (fun y => (inner ℝ u y : EReal) - f y) x)
  have peak (u : ℝ) (hu : 0 < u) (x : ℝ) :
      x*u - Real.exp x ≤ u * Real.log u - u := by
    by_cases hx : x = Real.log u
    · rw [hx,Real.exp_log hu,mul_comm]
    · exact (exp_strict_peak u hu x hx).le
  have hz : fenchelConjugate f 0 = 0 := by
    apply le_antisymm
    · refine iSup_le (fun x => ?_)
      rw [pair,mul_zero,← EReal.coe_zero,EReal.coe_le_coe_iff]
      linarith [Real.exp_pos x]
    · by_contra! ht
      obtain ⟨r,hlt,hr⟩ := EReal.exists_between_coe_real ht
      have hr' : r < 0 := by exact_mod_cast hr
      have h := (minor 0 (Real.log (-r))).trans_lt hlt
      rw [EReal.coe_lt_coe_iff,Real.exp_log (neg_pos.mpr hr')] at h
      linarith
  have hn (x : ℝ) : (0:ℝ) ∉ SourceSubdifferential f x := by
    intro hg
    have h := fenchel_contact f hp x 0
    have eq := h.2.2.mp (h.2.1.mp hg)
    rw [hz,add_zero,inner_zero_left] at eq
    exact (Real.exp_pos x).ne' (EReal.coe_eq_coe_iff.mp eq)
  refine ⟨?_,?_,show fenchelConjugate f 0 < ⊤ by rw [hz]; simp,
    fun x => ⟨hn x,by rw [Real.deriv_exp]; exact (Real.exp_pos x).ne'⟩,?_⟩
  · intro u
    split_ifs with hu he
    · apply le_antisymm
      · refine iSup_le (fun x => ?_)
        rw [pair]
        exact EReal.coe_le_coe_iff.mpr (peak u hu x)
      · simpa only [Real.exp_log hu,mul_comm (Real.log u)] using minor u (Real.log u)
    · exact he ▸ hz
    · have hneg : u < 0 := lt_of_le_of_ne (not_lt.mp hu) he
      by_contra htop
      obtain ⟨r,hlt,_⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr htop)
      let x := (|r|+2)/u
      have hxu : x*u = |r|+2 := div_mul_cancel₀ _ he
      have hx : x ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le
      have h := EReal.coe_lt_coe_iff.mp ((minor u x).trans_lt hlt)
      linarith [Real.exp_le_one_iff.mpr hx,le_abs_self r]
  · intro u hu x
    constructor
    · intro hm
      by_contra hx
      have h := hm (Real.log u)
      rw [Real.exp_log hu] at h
      linarith [exp_strict_peak u hu x hx]
    · rintro rfl y
      rw [Real.exp_log hu,mul_comm (Real.log u)]
      exact peak u hu y
  · refine ⟨fenchel_domain f hp,?_⟩
    intro sub
    obtain ⟨x,hx⟩ := Set.mem_iUnion.mp (sub (show (0:ℝ) ∈ effectiveDomain (fenchelConjugate f) from
      show fenchelConjugate f 0 < ⊤ by rw [hz]; simp))
    exact hn x hx

end BanditRL.OnlineConvex

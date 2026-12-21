import BanditRLProof.OnlineGroupedDual
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
/-!
Orabona v10, Definition 4.22, Remark 4.23, Lemma 4.24 and Theorem 4.25 on printed pages 42–43.
The negative square is our witness for the remark. The gradient estimate includes zero modulus.
-/

open Finset
open Set
noncomputable section
namespace BanditRL.OnlineLearning.GroupNorm

/-- Differentiability on an open superset and a dual Lipschitz condition on the given set. Supply normLaw separately. -/
def smoothRelative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p f : E → ℝ) (V : Set E) (s : ℝ) : Prop :=
  0 ≤ s ∧ (∃ W : Set E, IsOpen W ∧ V ⊆ W ∧ DifferentiableOn ℝ f W) ∧
  ∀ x ∈ V, ∀ y ∈ V,
    supportValue p (fun u => fderiv ℝ f x u - fderiv ℝ f y u) ≤ s * p (x-y)

theorem directional_change {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {p f : E → ℝ} {V : Set E} {s : ℝ}
    (hp : normLaw p) (hf : smoothRelative p f V s) {x y : E} (hx : x ∈ V) (hy : y ∈ V)
    (u : E) : |fderiv ℝ f y u - fderiv ℝ f x u| ≤ p u * (s * p (y-x)) := by
  let g := (fderiv ℝ f y - fderiv ℝ f x).toLinearMap
  have h : supportValue p g ≤ s * p (y-x) := hf.2.2 y hy x hx
  have b := (support_attained hp g).2
  refine abs_le.mpr ⟨?_, (b u).trans (mul_le_mul_of_nonneg_left h (hp.1 _))⟩
  have eh : p (-u) = p u := by simpa using hp.2.2.1 (-1) u
  have hu := b (-u)
  rw [map_neg,eh] at hu
  exact neg_le.mp (hu.trans (mul_le_mul_of_nonneg_left h (hp.1 _)))

theorem segment_compare {g D : ℝ → ℝ} {c : ℝ}
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (D t) t)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, D t ≤ c*t) : g 1 - g 0 ≤ c/2 := by
  let F (t : ℝ) := c/2 * t^2 - g t
  have h : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt F (c*t-D t) t := by
    intro t ht
    convert ((hasDerivAt_pow 2 t).const_mul (c/2)).sub (hd t ht) using 1
    norm_num
    ring
  have hm : MonotoneOn F (Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (h t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (h t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(h t (interior_subset ht)).deriv]
      exact sub_nonneg.mpr (hb t (interior_subset ht))
  have h01 := hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [F,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,one_pow,mul_one,mul_zero] at h01
  linarith

theorem smooth_remainder :
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {p f : E → ℝ} {V : Set E} {s : ℝ}, normLaw p → smoothRelative p f V s →
    ∀ x y, (∀ t ∈ Set.Icc (0:ℝ) 1, x + t • (y-x) ∈ V) →
      |f y - f x - fderiv ℝ f x (y-x)| ≤ s / 2 * (p (y-x))^2 := by
  intro E _ _ _ p f V s hp hf x y hseg
  obtain ⟨W,hW,hsub,hw⟩ := hf.2.1
  let u := y-x
  let a (t : ℝ) := x + t • u
  let g (t : ℝ) := f (a t) - t * fderiv ℝ f x u
  let D (t : ℝ) := fderiv ℝ f (a t) u - fderiv ℝ f x u
  have hx : x ∈ V := by simpa using hseg 0 (left_mem_Icc.mpr zero_le_one)
  have hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (D t) t := by
    intro t ht
    have ha : HasDerivAt a u t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const u).const_add x
    have hft : DifferentiableAt ℝ f (a t) :=
      hw.differentiableAt (hW.mem_nhds (hsub (hseg t ht)))
    simpa only [one_mul] using (hft.hasFDerivAt.comp_hasDerivAt t ha).sub
      ((hasDerivAt_id' t).mul_const (fderiv ℝ f x u))
  have hb : ∀ t ∈ Icc (0:ℝ) 1, |D t| ≤ s * (p u)^2 * t := by
    intro t ht
    have ht' : a t ∈ V := hseg t ht
    refine (directional_change hp hf hx ht' u).trans ?_
    rw [show a t - x = t • u by simp [a],hp.2.2.1,abs_of_nonneg ht.1]
    exact le_of_eq (by ring)
  have hi := segment_compare hd (fun t ht => (abs_le.mp (hb t ht)).2)
  have lo := segment_compare (g := fun t => -g t) (D := fun t => -D t)
    (fun t ht => (hd t ht).neg) (fun t ht => neg_le.mpr (abs_le.mp (hb t ht)).1)
  have he : g 1 - g 0 = f y - f x - fderiv ℝ f x (y-x) := by
    simp [g,a,u,add_sub_cancel]
    ring
  rw [← he]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem quadratic_test {s b a : ℝ} (hs : 0 ≤ s)
    (h : ∀ t : ℝ, t * b ≤ a + s/2 * t^2) : b^2 ≤ 2 * s * a := by
  rcases hs.eq_or_lt with h0|hp
  · subst s
    by_cases hb : b = 0
    · simp [hb]
    have hx := h ((a+1)/b)
    rw [div_mul_cancel₀ _ hb] at hx
    linarith
  have hx := h (b/s)
  field_simp at hx
  linarith

theorem smooth_gradient :
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {p f : E → ℝ} {s : ℝ}, normLaw p → smoothRelative p f Set.univ s →
    BddBelow (Set.range f) → ∀ x,
      (supportValue p (fderiv ℝ f x))^2 ≤ 2 * s * (f x - sInf (Set.range f)) := by
  intro E _ _ _ p f s hp hf hl x
  let D := fderiv ℝ f x
  obtain ⟨u,hu,he⟩ := (support_attained hp D.toLinearMap).1
  change D u = supportValue p (fderiv ℝ f x) at he
  apply quadratic_test hf.1
  intro t
  let y := x + (-t) • u
  have hr := (abs_le.mp (smooth_remainder hp hf x y (fun _ _ => mem_univ _))).2
  have hd : y - x = (-t) • u := by simp [y]
  rw [hd,map_smul,smul_eq_mul,hp.2.2.1,mul_pow,sq_abs,neg_sq] at hr
  have hu' : (p u)^2 ≤ 1 := by nlinarith [hp.1 u]
  have hb := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hu' (sq_nonneg t)) (div_nonneg hf.1 (by norm_num : (0:ℝ) ≤ 2))
  rw [← he]
  change fderiv ℝ f x u = _ at he
  unfold D
  linarith [csInf_le hl (mem_range_self y)]

theorem negative_square :
  let f := fun x : ℝ => -(x^2)
  smoothRelative (fun x => |x|) f Set.univ 2 ∧ ¬ ConvexOn ℝ Set.univ f := by
  intro f
  have h (x : ℝ) : HasDerivAt f (-(2*x)) x := by
    simpa [f] using (hasDerivAt_pow 2 x).neg
  refine ⟨⟨by norm_num,⟨univ,isOpen_univ,Subset.rfl,
    fun x _ => (h x).differentiableAt.differentiableWithinAt⟩,?_⟩,?_⟩
  · intro x _ y _
    apply csSup_le
    · exact ⟨_,0,by simp,rfl⟩
    rintro _ ⟨u,hu,rfl⟩
    rw [(h x).hasFDerivAt.fderiv,(h y).hasFDerivAt.fderiv]
    change u * -(2*x) - u * -(2*y) ≤ 2 * |x-y|
    calc
      _ ≤ |u * -(2*x) - u * -(2*y)| := le_abs_self _
      _ = 2 * |x-y| * |u| := by
        rw [show u * -(2*x) - u * -(2*y) = -(2*(x-y)*u) by ring,abs_neg,abs_mul,abs_mul]
        norm_num
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hu
  · intro hc
    have h0 := hc.2 (mem_univ (-1:ℝ)) (mem_univ (1:ℝ))
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    norm_num [f,smul_eq_mul] at h0

end BanditRL.OnlineLearning.GroupNorm

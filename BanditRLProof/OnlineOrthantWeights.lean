import BanditRLProof.OnlineGroupedNorm
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-!
Orabona v10, Theorem 7.21 on printed page 116, attributed to Kakade et al. (2009), Theorem 18.
An auxiliary supporting functional construction for the outer norm.
-/

open Finset
open Set
noncomputable section
namespace BanditRL.OnlineLearning.GroupNorm

/-- Squared outer norm after coordinate square roots. Off the positive orthant real square root truncates negative coordinates to zero. -/
def squareOrthant {I : Type*} (q : (I → ℝ) → ℝ) (z : I → ℝ) : ℝ :=
  (q (fun i => Real.sqrt (z i)))^2

/-- Subadditivity restricted to coordinatewise nonnegative vectors. -/
def orthantTriangle {I : Type*} (q : (I → ℝ) → ℝ) : Prop :=
  ∀ a b : I → ℝ, (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) →
    squareOrthant q (a+b) ≤ squareOrthant q a + squareOrthant q b

theorem orthant_scale {I : Type*} {q : (I → ℝ) → ℝ} (hq : normLaw q)
    (c : ℝ) (hc : 0 < c) (x : I → ℝ) : squareOrthant q (c • x) = c * squareOrthant q x := by
  have he : (fun i => Real.sqrt ((c • x) i)) =
      Real.sqrt c • (fun i => Real.sqrt (x i)) := by
    funext i
    exact Real.sqrt_mul hc.le _
  unfold squareOrthant
  rw [he,hq.2.2.1,mul_pow,sq_abs,Real.sq_sqrt hc.le]

theorem orthant_add {I : Type*} [Fintype I] {q : (I → ℝ) → ℝ}
    (hq : normLaw q) (ha : absoluteSymmetry q) (ht : orthantTriangle q)
    (x y : I → ℝ) : squareOrthant q (x+y) ≤ squareOrthant q x + squareOrthant q y := by
  let pos (z : I → ℝ) := fun i => max (z i) 0
  have he (z : I → ℝ) : squareOrthant q z = squareOrthant q (pos z) := by
    have h : (fun i => Real.sqrt (z i)) = fun i => Real.sqrt (pos z i) := by
      funext i
      rcases le_total 0 (z i) with h|h
      · simp [pos,max_eq_left h]
      · simp [pos,max_eq_right h,Real.sqrt_eq_zero_of_nonpos h]
    unfold squareOrthant
    rw [h]
  rw [he x,he y]
  refine le_trans ?_ (ht (pos x) (pos y) (fun _ => le_max_right _ _) (fun _ => le_max_right _ _))
  unfold squareOrthant
  apply pow_le_pow_left₀ (hq.1 _)
  apply coordinate_mono hq ha
  intro i
  rw [abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (add_le_add (le_max_left _ _) (le_max_left _ _))

theorem orthant_square {I : Type*} [Fintype I] {q : (I → ℝ) → ℝ}
    (hq : normLaw q) (ha : absoluteSymmetry q) (z : I → ℝ) :
    squareOrthant q (fun i => (z i)^2) = (q z)^2 := by
  unfold squareOrthant
  congr 1
  exact le_antisymm (coordinate_mono hq ha _ _ (fun i => by simp [Real.sqrt_sq_eq_abs]))
    (coordinate_mono hq ha _ _ (fun i => by simp [Real.sqrt_sq_eq_abs]))

theorem sublinear_touch {E : Type*} [AddCommGroup E] [Module ℝ E] {N : E → ℝ}
    (hn : ∀ x, 0 ≤ N x) (h0 : N 0 = 0)
    (hs : ∀ c : ℝ, 0 < c → ∀ x, N (c • x) = c * N x)
    (ha : ∀ x y, N (x+y) ≤ N x + N y) (r : E) :
    ∃ c : E →ₗ[ℝ] ℝ, c r = N r ∧ ∀ z, c z ≤ N z := by
  by_cases hr : r = 0
  · subst r
    exact ⟨0,h0.symm,hn⟩
  let f : E →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton r (N r) hr
  have hf : ∀ z : f.domain, f z ≤ N z := by
    rintro ⟨x,hx⟩
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [LinearPMap.mkSpanSingleton'_apply,smul_eq_mul]
    rcases le_or_gt a 0 with h|h
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg h (hn _)) (hn _)
    · exact (hs a h r).symm.le
  obtain ⟨c,he,hc⟩ := exists_extension_of_le_sublinear f N hs ha hf
  refine ⟨c,?_,hc⟩
  rw [← f.domain.coe_mk r (Submodule.mem_span_singleton_self _),he,
    LinearPMap.mkSpanSingleton'_apply_self]

theorem orthant_weights :
  ∀ {I : Type*} [Fintype I] {q : (I → ℝ) → ℝ},
    normLaw q → absoluteSymmetry q → orthantTriangle q → ∀ r : I → ℝ,
    ∃ c : (I → ℝ) →ₗ[ℝ] ℝ, (∀ z, (∀ i, 0 ≤ z i) → 0 ≤ c z) ∧
      (∀ z : I → ℝ, c (fun i => (z i)^2) ≤ (q z)^2) ∧
      c (fun i => (r i)^2) = (q r)^2 := by
  intro I _ q hq ha ht r
  have h0 : squareOrthant q 0 = 0 := by
    simp [squareOrthant,show (fun _ : I => (0:ℝ)) = 0 from rfl,(hq.2.1 _).mpr rfl]
  obtain ⟨c,he,hc⟩ := sublinear_touch (N := squareOrthant q) (fun _ => sq_nonneg _)
    h0 (orthant_scale hq) (orthant_add hq ha ht) (fun i => (r i)^2)
  refine ⟨c,?_,fun z => (hc _).trans (orthant_square hq ha z).le,
    he.trans (orthant_square hq ha r)⟩
  intro z hz
  have h : (fun i => Real.sqrt ((-z) i)) = 0 := by
    funext i
    exact Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr (hz i))
  have hb := hc (-z)
  rw [map_neg,squareOrthant,h,(hq.2.1 _).mpr rfl] at hb
  linarith

end BanditRL.OnlineLearning.GroupNorm

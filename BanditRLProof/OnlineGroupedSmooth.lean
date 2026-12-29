import BanditRLProof.OnlineSmoothCriterion
import BanditRLProof.OnlineOrthantWeights
/-!
Orabona v10, Theorem 7.21 on printed page 116, attributed to Kakade et al. (2009), Theorem 18.
The inner norm can be any norm on a finite-dimensional real space. The test file includes the original coordinate hypotheses.
-/

open Finset
open Set
noncomputable section
namespace BanditRL.OnlineLearning.GroupNorm

/-- Full square of the norm, smooth relative to that norm on the whole space. -/
def squareSmooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E → ℝ) (s : ℝ) : Prop :=
  smoothRelative p (fun x => (p x)^2) Set.univ s

theorem square_upper {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p : E → ℝ} {a : ℝ} (hp : normLaw p) (ha : squareSmooth p a)
    (x h : E) : (p (x+h))^2 ≤ (p x)^2 +
      fderiv ℝ (fun z => (p z)^2) x h + a/2 * (p h)^2 := by
  have hu := (abs_le.mp (smooth_remainder hp ha x (x+h) (fun _ _ => mem_univ _))).2
  rw [add_sub_cancel_left] at hu
  linarith

theorem weight_tangent {I : Type*} [Fintype I] {q : (I → ℝ) → ℝ} {b : ℝ}
    (hq : normLaw q) (hb : squareSmooth q b) (r z : I → ℝ) (c : (I → ℝ) →ₗ[ℝ] ℝ)
    (hc : ∀ u, (∀ i, 0 ≤ u i) → 0 ≤ c u)
    (hu : ∀ u : I → ℝ, c (fun i => (u i)^2) ≤ (q u)^2)
    (he : c (fun i => (r i)^2) = (q r)^2) :
    fderiv ℝ (fun u => (q u)^2) r (z-r) ≤ c (fun i => (z i)^2) - (q r)^2 := by
  let h := z-r
  apply sub_nonpos.mp
  apply vanishing_step (c := b/2 * (q h)^2)
    (mul_nonneg (div_nonneg hb.1 (by norm_num)) (sq_nonneg _))
  intro t ht
  have hl := hu (r + (-t) • h)
  have hid : (fun i => ((r + (-t) • h) i)^2) =
      (1+t) • (fun i => (r i)^2) - t • (fun i => (z i)^2) +
      (t+t^2) • (fun i => (h i)^2) := by
    funext i
    simp only [h,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [hid,map_add,map_sub,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,he] at hl
  have hh := square_upper hq hb r ((-t) • h)
  rw [map_smul,smul_eq_mul,hq.2.2.1,mul_pow,sq_abs,neg_sq] at hh
  apply le_of_mul_le_mul_left _ ht
  have hz := mul_nonneg (by positivity : 0 ≤ t+t^2) (hc (fun i => (h i)^2) (fun _ => sq_nonneg _))
  dsimp [h] at *
  linarith

theorem size_change {I E : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E]
    {p : E → ℝ} {q : (I → ℝ) → ℝ} (hp : normLaw p) (hq : normLaw q)
    (ha : absoluteSymmetry q) (X H : I → E) :
    q ((fun i => p (X i + H i)) - (fun i => p (X i))) ≤ grouped p q H := by
  apply coordinate_mono hq ha
  intro i
  rw [abs_of_nonneg (hp.1 (H i)),Pi.sub_apply]
  have hl := hp.2.2.2 (X i + H i) (-(H i))
  have he : p (-(H i)) = p (H i) := by simpa using hp.2.2.1 (-1) (H i)
  rw [add_neg_cancel_right,he] at hl
  exact abs_le.mpr ⟨by linarith,by linarith [hp.2.2.2 (X i) (H i)]⟩

theorem weighted_columns {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p : E → ℝ} {q : (I → ℝ) → ℝ} {a : ℝ}
    (hp : normLaw p) (ha : squareSmooth p a) (X H : I → E)
    (c : (I → ℝ) →ₗ[ℝ] ℝ) (hc : ∀ u, (∀ i, 0 ≤ u i) → 0 ≤ c u)
    (hu : ∀ u : I → ℝ, c (fun i => (u i)^2) ≤ (q u)^2) :
    c (fun i => (p (X i + H i))^2) ≤ c (fun i => (p (X i))^2) +
      c (fun i => fderiv ℝ (fun z => (p z)^2) (X i) (H i)) + a/2 * (grouped p q H)^2 := by
  let D := fun i => fderiv ℝ (fun z => (p z)^2) (X i) (H i)
  have hl := hc ((fun i => (p (X i))^2) + D + (a/2) • (fun i => (p (H i))^2) -
    (fun i => (p (X i + H i))^2)) (fun i => sub_nonneg.mpr (square_upper hp ha (X i) (H i)))
  rw [map_sub,map_add,map_add,map_smul,smul_eq_mul] at hl
  exact le_trans (sub_nonneg.mp hl) (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (hu (fun i => p (H i))) (div_nonneg ha.1 (by norm_num))))

theorem group_model {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p : E → ℝ} {q : (I → ℝ) → ℝ} {a b : ℝ}
    (hp : normLaw p) (hq : normLaw q) (hs : absoluteSymmetry q) (ht : orthantTriangle q)
    (ha : squareSmooth p a) (hb : squareSmooth q b) :
    ∃ G, upperModel (grouped p q) (a+b) G := by
  suffices aux : ∀ X : I → E, ∃ L : (I → E) →L[ℝ] ℝ, ∀ H : I → E,
      (grouped p q (X+H))^2 ≤ (grouped p q X)^2 + L H + (a+b)/2 * (grouped p q H)^2 by
    choose G hG using aux
    exact ⟨G,hG⟩
  intro X
  let r := fun i => p (X i)
  obtain ⟨c,hc,hu,he⟩ := orthant_weights hq hs ht r
  let L : (I → E) →ₗ[ℝ] ℝ :=
    { toFun := fun H => c (fun i => fderiv ℝ (fun z => (p z)^2) (X i) (H i))
      map_add' := by
        intro H K
        rw [← map_add]
        congr 1
        funext i
        simp only [Pi.add_apply,map_add]
      map_smul' := by
        intro t H
        rw [RingHom.id_apply,← map_smul]
        congr 1
        funext i
        simp only [Pi.smul_apply,map_smul] }
  refine ⟨⟨L,L.continuous_of_finiteDimensional⟩,?_⟩
  intro H
  let z := fun i => p (X i + H i)
  have hout := square_upper hq hb r (z-r)
  rw [add_sub_cancel] at hout
  have hlin := weight_tangent hq hb r z c hc hu he
  have hin := weighted_columns hp ha X H c hc hu
  change c (fun i => (z i)^2) ≤ c (fun i => (r i)^2) + L H + _ at hin
  rw [he] at hin
  have herr : b/2 * (q (z-r))^2 ≤ b/2 * (grouped p q H)^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hq.1 _) (size_change hp hq hs X H) 2)
      (div_nonneg hb.1 (by norm_num))
  change (q z)^2 ≤ (q r)^2 + L H + (a+b)/2 * (grouped p q H)^2
  linarith

theorem grouped_smooth :
  ∀ {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p : E → ℝ} {q : (I → ℝ) → ℝ} {a b : ℝ},
    normLaw p → normLaw q → absoluteSymmetry q → orthantTriangle q →
    squareSmooth p a → squareSmooth q b → squareSmooth (grouped p q) (a+b) := by
  intro I E _ _ _ _ p q a b hp hq hs ht ha hb
  obtain ⟨_,hm⟩ := group_model hp hq hs ht ha hb
  exact (model_smooth (grouped_norm hp hq hs) (add_nonneg ha.1 hb.1) hm).2

end BanditRL.OnlineLearning.GroupNorm

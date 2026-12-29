import BanditRLProof.OnlinePowerLine
/-!
Orabona v10, Corollary 7.22 on printed page 116.
Bound the second derivative along each line separately. No second Fréchet derivative at zero is required.
-/

open Finset
open Set
noncomputable section
namespace BanditRL.OnlineLearning.GroupNorm

/-- Directional derivative of the full squared power norm. At the origin the slope is zero. -/
def squareSlope {I : Type*} [Fintype I] (p : ℝ) (x h : I → ℝ) : ℝ :=
  2 * (powerEnergy p x) ^ (2/p - 1) * powerSlope p x h

theorem energy_positive {I : Type*} [Fintype I] {p : ℝ} (hp : 2 ≤ p)
    {x : I → ℝ} (hx : x ≠ 0) : 0 < powerEnergy p x := by
  have hn := (power_norm (I := I) (p := p) (by linarith)).1
  by_contra! h
  have he : powerEnergy p x = 0 := le_antisymm h (sum_nonneg fun i _ => by positivity)
  apply hx
  apply (hn.2.1 _).mp
  change (powerEnergy p x) ^ (1/p) = 0
  rw [he,Real.zero_rpow (div_ne_zero one_ne_zero (by linarith))]

theorem through_origin {I : Type*} [Fintype I] {p : ℝ} (hp : 2 ≤ p)
    (x h : I → ℝ) {t : ℝ} (hz : x + t • h = 0) :
    (fun s : ℝ => (powerSize p (x + s • h))^2) =
      (fun s : ℝ => (s-t)^2 * (powerSize p h)^2) := by
  funext s
  have he : x + s • h = (s-t) • h := by
    rw [sub_smul,eq_neg_of_add_eq_zero_left hz]
    abel
  rw [he,(power_norm (I := I) (p := p) (by linarith)).1.2.2.1,mul_pow,sq_abs]

theorem square_line_derivative {I : Type*} [Fintype I] {p : ℝ} (hp : 2 ≤ p)
    (x h : I → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (powerSize p (x + s • h))^2)
      (squareSlope p (x + t • h) h) t := by
  by_cases hz : x + t • h = 0
  · rw [through_origin hp x h hz,hz]
    simpa [squareSlope,powerSlope] using
      (((hasDerivAt_id' t).sub_const t).pow 2).mul_const ((powerSize p h)^2)
  have h0 : 0 < p := by linarith
  have d := (line_power hp x h t).1.rpow_const (p := 2/p)
    (Or.inl (energy_positive hp hz).ne')
  simp_rw [power_square]
  unfold squareSlope powerEnergy at *
  convert d using 1
  field_simp

theorem zero_line_curvature {I : Type*} [Fintype I] {p : ℝ} (hp : 2 ≤ p)
    (x h : I → ℝ) {t : ℝ} (hz : x + t • h = 0) :
    HasDerivAt (fun s : ℝ => squareSlope p (x + s • h) h)
      (2 * (powerSize p h)^2) t := by
  have he : (fun s : ℝ => squareSlope p (x + s • h) h) =
      (fun s : ℝ => 2 * (s-t) * (powerSize p h)^2) := by
    funext s
    have hd := square_line_derivative hp x h s
    rw [through_origin hp x h hz] at hd
    apply hd.unique
    simpa using (((hasDerivAt_id' s).sub_const t).pow 2).mul_const ((powerSize p h)^2)
  rw [he]
  simpa using (((hasDerivAt_id' t).sub_const t).const_mul 2).mul_const ((powerSize p h)^2)

theorem powered_charge {I : Type*} [Fintype I] {p : ℝ} (hp : 2 ≤ p)
    {z : I → ℝ} (hz : z ≠ 0) (h : I → ℝ) :
    (powerEnergy p z) ^ (2/p - 1) * powerCharge p z h ≤ (powerSize p h)^2 := by
  have he := energy_positive hp hz
  have ht := mul_le_mul_of_nonneg_left (weighted_power hp z h)
    (by positivity : 0 ≤ (powerEnergy p z) ^ (2/p-1))
  rw [← mul_assoc,← Real.rpow_add he,show 2/p-1+(1-2/p) = 0 by ring,Real.rpow_zero,one_mul] at ht
  exact ht

theorem second_bound {p S A C R : ℝ} (hp : 2 ≤ p) (hS : 0 < S)
    (hc : S ^ (2/p-1) * C ≤ R) :
    2 * ((p*A) * (2/p-1) * S ^ (2/p-1-1)) * A +
      2 * S ^ (2/p-1) * ((p-1)*C) ≤ 2 * (p-1) * R := by
  have hp' : 0 < p := by linarith
  have ht : 2/p-1 ≤ 0 := sub_nonpos.mpr ((div_le_one hp').mpr hp)
  have hn := mul_nonpos_of_nonpos_of_nonneg ht
    (show 0 ≤ 2*p * A^2 * S ^ (2/p-1-1) by positivity)
  have hm := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ 2*(p-1))
  linarith

theorem line_curvature :
  ∀ {I : Type*} [Fintype I] {p : ℝ}, 2 ≤ p → ∀ (x h : I → ℝ) (t : ℝ),
    HasDerivAt (fun s : ℝ => (powerSize p (x + s • h))^2)
      (squareSlope p (x + t • h) h) t ∧
    ∃ B : ℝ, HasDerivAt (fun s : ℝ => squareSlope p (x + s • h) h) B t ∧
      B ≤ 2 * (p-1) * (powerSize p h)^2 := by
  intro I _ p hp x h t
  refine ⟨square_line_derivative hp x h t,?_⟩
  by_cases hz : x + t • h = 0
  · refine ⟨_,zero_line_curvature hp x h hz,?_⟩
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hS := energy_positive hp hz
  obtain ⟨hs,ha⟩ := line_power hp x h t
  have hd := ((hs.rpow_const (p := 2/p-1) (Or.inl hS.ne')).const_mul 2).mul ha
  exact ⟨_,hd,second_bound hp hS (powered_charge hp hz h)⟩

end BanditRL.OnlineLearning.GroupNorm

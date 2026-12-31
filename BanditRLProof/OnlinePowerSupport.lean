import BanditRLProof.OnlinePowerContact

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, pp. 82–84.
Transfer dual curvature to a primal support and a chord inequality, including the endpoint.
-/

open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineBregman
open scoped ENNReal

noncomputable section

namespace BanditRL.OnlineConvex

theorem coord_conjugate_rate {p : ℝ} (hp : 1 < p) (ht : p ≤ 2) :
    ∃ q : ℝ, 2 ≤ q ∧ (ENNReal.ofReal p)⁻¹ + (ENNReal.ofReal q)⁻¹ = 1 ∧
      (q-1) * (p-1) = 1 := by
  have hp0 : 0 < p := by linarith
  have hd : 0 < p-1 := by linarith
  let q := p/(p-1)
  have hq : 2 ≤ q := (le_div_iff₀ hd).mpr (by linarith)
  have hq0 : 0 < q := by linarith
  have he : p⁻¹ + q⁻¹ = 1 := by
    dsimp [q]
    field_simp
    ring
  refine ⟨q,hq,?_,?_⟩
  · rw [← ENNReal.ofReal_inv_of_pos hp0,← ENNReal.ofReal_inv_of_pos hq0,
      ← ENNReal.ofReal_add (by positivity) (by positivity),he,ENNReal.ofReal_one]
  · dsimp [q]
    field_simp
    ring

theorem coord_square_support {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1 ≤ p) (ht : p ≤ 2)
    (x : EuclideanSpace ℝ ι) :
    ∃ z : EuclideanSpace ℝ ι, ∀ y : EuclideanSpace ℝ ι,
      coordLp (ENNReal.ofReal p) x ^ 2 / 2 + inner ℝ z (y-x) +
        (p-1)/2 * coordLp (ENNReal.ofReal p) (y-x) ^ 2 ≤ coordLp (ENNReal.ofReal p) y ^ 2 / 2 := by
  rcases hp.eq_or_lt with rfl|h
  · have hc : (ENNReal.ofReal 1)⁻¹ + (⊤ : ℝ≥0∞)⁻¹ = 1 := by simp
    obtain ⟨z,hz⟩ := coord_square_contact _ _ hc x
    refine ⟨z,fun y => ?_⟩
    rw [inner_sub_right]
    linarith only [hz,coord_square_pairing _ _ hc y z]
  obtain ⟨q,hq,hc,he⟩ := coord_conjugate_rate h ht
  let P := coordLp (ι := ι) (ENNReal.ofReal p)
  let Q := coordLp (ι := ι) (ENNReal.ofReal q)
  have hP : normLaw P := coordinate_norm_law _ (ENNReal.one_le_ofReal.mpr hp)
  have hQ : normLaw Q := coordinate_norm_law _ (ENNReal.one_le_ofReal.mpr (by linarith))
  obtain ⟨z,hz⟩ := coord_square_contact _ _ hc x
  refine ⟨z,fun y => ?_⟩
  obtain ⟨v,hv,hv'⟩ := conjugate_witness (ENNReal.ofReal q) (ENNReal.ofReal p)
    (by rw [add_comm,hc]) (y-x)
  let r := (p-1) * P (y-x)
  let u := r • v
  have hr : 0 ≤ r := mul_nonneg (by linarith) (hP.1 _)
  have hu : Q u ≤ r := by
    rw [show u = r • v from rfl,hQ.2.2.1,abs_of_nonneg hr]
    exact mul_le_of_le_one_right hr hv
  have hcst : (q-1) * Q u ^ 2 ≤ (p-1) * P (y-x) ^ 2 := by
    calc
      _ ≤ (q-1) * r ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hQ.1 u) hu 2) (by linarith)
      _ = ((q-1)*(p-1)) * ((p-1) * P (y-x) ^ 2) := by dsimp [r]; ring
      _ = _ := by rw [he,one_mul]
  have heq : inner ℝ u (y-x) = (p-1) * P (y-x) ^ 2 := by
    rw [show u = r • v from rfl,real_inner_smul_left,real_inner_comm,hv']
    dsimp [r,P]
    ring
  have hupp := coord_contact_upper _ hq hc x z hz u
  have hlo := coord_square_pairing _ _ hc y (z+u)
  rw [inner_add_left] at hlo
  rw [inner_sub_right] at heq ⊢
  dsimp [P,Q] at hcst heq
  linarith only [heq,hcst,hupp,hlo,hz]

theorem coord_square_chord {ι : Type*} [Fintype ι] {p : ℝ} (hp : 1 ≤ p) (ht : p ≤ 2)
    (x y : EuclideanSpace ℝ ι) (a : ℝ) (ha : 0 < a) (hb : a < 1) :
    coordLp (ENNReal.ofReal p) (a • x + (1-a) • y) ^ 2 / 2 ≤
      a * (coordLp (ENNReal.ofReal p) x ^ 2 / 2) +
      (1-a) * (coordLp (ENNReal.ofReal p) y ^ 2 / 2) -
      (p-1)/2 * a * (1-a) * coordLp (ENNReal.ofReal p) (x-y) ^ 2 := by
  let v := a • x + (1-a) • y
  let P := coordLp (ι := ι) (ENNReal.ofReal p)
  have law : normLaw P := coordinate_norm_law _ (ENNReal.one_le_ofReal.mpr hp)
  obtain ⟨z,hz⟩ := coord_square_support hp ht v
  have hx := hz x
  have hy := hz y
  have ex : x-v = (1-a) • (x-y) := by dsimp [v]; module
  have ey : y-v = (-a) • (x-y) := by dsimp [v]; module
  change P v ^ 2 / 2 + inner ℝ z (x-v) + (p-1)/2 * P (x-v)^2 ≤ P x ^ 2 / 2 at hx
  change P v ^ 2 / 2 + inner ℝ z (y-v) + (p-1)/2 * P (y-v)^2 ≤ P y ^ 2 / 2 at hy
  rw [ex,law.2.2.1,abs_of_pos (sub_pos.mpr hb),real_inner_smul_right] at hx
  rw [ey,law.2.2.1,abs_neg,abs_of_pos ha,real_inner_smul_right] at hy
  change P v ^ 2 / 2 ≤ a * (P x ^ 2 / 2) + (1-a) * (P y ^ 2 / 2) -
    (p-1)/2 * a * (1-a) * P (x-y) ^ 2
  linarith only [mul_le_mul_of_nonneg_left hx ha.le,
    mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hb.le)]

end BanditRL.OnlineConvex

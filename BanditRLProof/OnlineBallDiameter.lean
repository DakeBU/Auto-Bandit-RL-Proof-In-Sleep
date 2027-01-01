import BanditRLProof.OnlineBoxDiameter

/-!
Francesco Orabona, arXiv 1912.13213v10, Section 4.2.4, pp. 40, 46–47.
Prove the attained diameter and coordinate width of a Euclidean ball, then compare the numerical bounds using a common width.
-/

open Set Finset
noncomputable section
namespace BanditRL.OnlineAdaGrad

theorem closed_ball_width {ι : Type*} [Fintype ι]
    (c : EuclideanSpace ℝ ι) (r : ℝ) (hr : 0 ≤ r) (i : ι) :
    IsGreatest {z : ℝ | ∃ x ∈ Metric.closedBall c r, ∃ y ∈ Metric.closedBall c r,
      z = |x i - y i|} (2 * r) ∧
    IsGreatest {z : ℝ | ∃ x ∈ Metric.closedBall c r, ∃ y ∈ Metric.closedBall c r,
      z = ‖x - y‖} (2 * r) := by
  classical
  let v : EuclideanSpace ℝ ι := PiLp.single 2 i r
  have vn : ‖v‖ = r := by simp [v, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg hr]
  have vi : v i = r := by simp [v]
  have hp : c + v ∈ Metric.closedBall c r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using vn.le
  have hm : c - v ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_right_comm, sub_self, zero_sub, norm_neg, vn]
  have sep : |(c + v) i - (c - v) i| = 2 * r := by
    rw [PiLp.add_apply, PiLp.sub_apply, vi, show c i + r - (c i - r) = 2*r by ring]
    exact abs_of_nonneg (by positivity)
  have axis (x y : EuclideanSpace ℝ ι) : |x i - y i| ≤ ‖x-y‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (x-y) i
  have ub (x y : EuclideanSpace ℝ ι) (hx : x ∈ Metric.closedBall c r)
      (hy : y ∈ Metric.closedBall c r) : ‖x-y‖ ≤ 2*r := by
    rw [← dist_eq_norm, two_mul]
    exact (dist_triangle_right x y c).trans (add_le_add hx hy)
  constructor
  · refine ⟨⟨_,hp,_,hm,sep.symm⟩, ?_⟩
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact (axis x y).trans (ub x y hx hy)
  · refine ⟨⟨_,hp,_,hm, le_antisymm (sep ▸ axis (c+v) (c-v)) (ub _ _ hp hm)⟩, ?_⟩
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact ub x y hx hy

theorem ball_width_estimate {ι : Type*} [Fintype ι] [Nonempty ι] (D : ℝ) (hD : 0 ≤ D)
    (g : ℕ → EuclideanSpace ℝ ι) (T : ℕ) :
    (1 / Real.sqrt (Fintype.card ι : ℝ)) * (∑ i, D * axisSize g T i) ≤
        D * Real.sqrt (∑ t ∈ range T, ‖g t‖^2) ∧
    D * Real.sqrt (∑ t ∈ range T, ‖g t‖^2) ≤ ∑ i, D * axisSize g T i := by
  rw [← Finset.mul_sum]
  have hp : 0 < Real.sqrt (Fintype.card ι : ℝ) := by positivity
  obtain ⟨h₁,h₂⟩ := source_equation4_5 g T
  refine ⟨?_, mul_le_mul_of_nonneg_left h₁ hD⟩
  rw [one_div, inv_mul_le_iff₀ hp]
  exact (mul_le_mul_of_nonneg_left h₂ hD).trans_eq (by ring)

end BanditRL.OnlineAdaGrad

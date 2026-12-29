import BanditRLProof.OnlineAxisEnergy

/-!
Francesco Orabona, arXiv 1912.13213v10, Section 4.2.4, pp. 40, 46–47.
Identify the attained maximum distance on a box and compare the widths with the scalar guarantee, including a cube with zero side length.
-/

open Set Finset
noncomputable section
namespace BanditRL.OnlineAdaGrad

theorem box_euclidean_diameter {ι : Type*} [Fintype ι] (a b : ι → ℝ) (hab : ∀ i, a i ≤ b i) :
    IsGreatest {z : ℝ | ∃ x y : EuclideanSpace ℝ ι,
      (∀ i, x i ∈ Icc (a i) (b i)) ∧ (∀ i, y i ∈ Icc (a i) (b i)) ∧ z = ‖x - y‖}
      (Real.sqrt (∑ i, (b i - a i)^2)) := by
  constructor
  · refine ⟨WithLp.toLp 2 b, WithLp.toLp 2 a, fun i => ⟨hab i, le_rfl⟩,
      fun i => ⟨le_rfl, hab i⟩, ?_⟩
    simp [EuclideanSpace.norm_eq, Real.norm_eq_abs]
  · rintro _ ⟨x,y,hx,hy,rfl⟩
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro i _
    rw [PiLp.sub_apply, Real.norm_eq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact abs_sub_le_iff.mpr ⟨sub_le_sub (hx i).2 (hy i).1,sub_le_sub (hy i).2 (hx i).1⟩

theorem box_width_estimate {ι : Type*} [Fintype ι] (a b : ι → ℝ) (hab : ∀ i, a i ≤ b i)
    (g : ℕ → EuclideanSpace ℝ ι) (T : ℕ) :
    ∃ D : ℝ, IsGreatest {z : ℝ | ∃ x y : EuclideanSpace ℝ ι,
      (∀ i, x i ∈ Icc (a i) (b i)) ∧ (∀ i, y i ∈ Icc (a i) (b i)) ∧ z = ‖x - y‖} D ∧
      ∑ i, (b i - a i) * axisSize g T i ≤ D * Real.sqrt (∑ t ∈ range T, ‖g t‖^2) := by
  exact ⟨_, box_euclidean_diameter a b hab, axis_weights (fun i => b i - a i) g T⟩

theorem cube_width_estimate {ι : Type*} [Fintype ι] [Nonempty ι] (L : ℝ) (hL : 0 ≤ L)
    (g : ℕ → EuclideanSpace ℝ ι) (T : ℕ) :
    let D := Real.sqrt (Fintype.card ι : ℝ) * L
    (1 / Real.sqrt (Fintype.card ι : ℝ)) * (D * Real.sqrt (∑ t ∈ range T, ‖g t‖^2)) ≤
        ∑ i, L * axisSize g T i ∧
    ∑ i, L * axisSize g T i ≤ D * Real.sqrt (∑ t ∈ range T, ‖g t‖^2) := by
  dsimp only
  rw [← Finset.mul_sum]
  have hp : 0 < Real.sqrt (Fintype.card ι : ℝ) := by positivity
  obtain ⟨h₁,h₂⟩ := source_equation4_5 g T
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₁ hL)
    field_simp
  · exact (mul_le_mul_of_nonneg_left h₂ hL).trans_eq (by ring)

end BanditRL.OnlineAdaGrad

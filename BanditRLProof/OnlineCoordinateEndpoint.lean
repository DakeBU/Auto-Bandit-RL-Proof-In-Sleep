import BanditRLProof.OnlineCoordinateNorm

/-!
Francesco Orabona, arXiv 1912.13213v10, Section 4.2.2, p. 41.
Bound the signed pairing at the endpoints. Construct maximizing points separately for the one ball and the infinity ball.
-/

open Set BanditRL.OnlineLearning.GroupNorm
open scoped InnerProductSpace ENNReal
noncomputable section
namespace BanditRL.OnlineConvex

theorem coordinate_endpoint_bound {ι : Type*} [Fintype ι] (u x : EuclideanSpace ℝ ι) :
    inner ℝ u x ≤ coordLp ∞ u * coordLp 1 x := by
  erw [EuclideanSpace.inner_eq_star_dotProduct u x, star_trivial, dotProduct, coordinate_one,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : |u i| ≤ coordLp ∞ u :=
    PiLp.norm_apply_le (WithLp.toLp ∞ u.ofLp : PiLp ∞ (fun _ : ι => ℝ)) i
  rw [mul_comm (x i)]
  exact (le_abs_self _).trans ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right h (abs_nonneg _)))

theorem coordinate_one_witness {ι : Type*} [Fintype ι] (u : EuclideanSpace ℝ ι) :
    ∃ x : EuclideanSpace ℝ ι, coordLp 1 x ≤ 1 ∧ inner ℝ u x = coordLp ∞ u := by
  classical
  rcases isEmpty_or_nonempty ι with h | h
  · have hu : u = 0 := by ext i; exact isEmptyElim i
    refine ⟨0, ?_, ?_⟩
    · rw [coordinate_one]
      simp
    · rw [inner_zero_right, hu, ((coordinate_norm_law ∞ le_top).2.1 _).mpr rfl]
  obtain ⟨i,hi⟩ := (coordinate_maximum u).1
  let a : ℝ := if 0 ≤ u i then 1 else -1
  refine ⟨EuclideanSpace.single i a, ?_, ?_⟩
  · rw [coordinate_one]
    simp [a, apply_ite abs]
  · erw [EuclideanSpace.inner_single_right i a u, ← hi]
    by_cases h : 0 ≤ u i
    · simp [a, h, abs_of_nonneg h]
    · simp [a, h, abs_of_neg (lt_of_not_ge h)]

theorem coordinate_top_witness {ι : Type*} [Fintype ι] (u : EuclideanSpace ℝ ι) :
    ∃ x : EuclideanSpace ℝ ι, coordLp ∞ x ≤ 1 ∧ inner ℝ u x = coordLp 1 u := by
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => if 0 ≤ u i then (1:ℝ) else -1)
  refine ⟨x, ?_, ?_⟩
  · rcases isEmpty_or_nonempty ι with h | h
    · have hx : x = 0 := by ext i; exact isEmptyElim i
      rw [((coordinate_norm_law ∞ le_top).2.1 _).mpr hx]
      exact zero_le_one
    obtain ⟨i,hi⟩ := (coordinate_maximum x).1
    rw [← hi]
    simp [x, apply_ite abs]
  · erw [EuclideanSpace.inner_eq_star_dotProduct u x, star_trivial, dotProduct, coordinate_one]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : 0 ≤ u i
    · simp [x, h, abs_of_nonneg h]
    · simp [x, h, abs_of_neg (lt_of_not_ge h)]

end BanditRL.OnlineConvex

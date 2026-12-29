import BanditRLProof.OnlineDualSize
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Section 4.2.2, p. 41.
Measure the same real coordinates with the product p norm. Identify the finite power formula and the attained maximum on a nonempty index set.
-/

open Set BanditRL.OnlineLearning.GroupNorm
open scoped InnerProductSpace ENNReal
noncomputable section
namespace BanditRL.OnlineConvex

def coordLp {ι : Type*} [Fintype ι] (p : ℝ≥0∞) (x : EuclideanSpace ℝ ι) : ℝ :=
  ‖(WithLp.toLp p x.ofLp : PiLp p (fun _ : ι => ℝ))‖

theorem coordinate_norm_law {ι : Type*} [Fintype ι] (p : ℝ≥0∞) (hp : 1 ≤ p) :
    normLaw (coordLp (ι := ι) p) := by
  letI : Fact (1 ≤ p) := ⟨hp⟩
  let T : EuclideanSpace ℝ ι → PiLp p (fun _ : ι => ℝ) :=
    fun x => WithLp.toLp p x.ofLp
  refine ⟨fun x => norm_nonneg (T x), fun x => ?_, fun r x => ?_, fun x y => ?_⟩
  · change ‖T x‖ = 0 ↔ x = 0
    rw [norm_eq_zero]
    constructor
    · intro h
      ext i
      exact congrArg (fun z : PiLp p (fun _ : ι => ℝ) => z i) h
    · rintro rfl
      rfl
  · exact norm_smul r (T x)
  · exact norm_add_le (T x) (T y)

theorem coordinate_norm_formula {ι : Type*} [Fintype ι] (p : ℝ≥0∞) (hp : 1 ≤ p) (hf : p ≠ ∞)
    (x : EuclideanSpace ℝ ι) :
    coordLp p x = (∑ i, |x i| ^ p.toReal) ^ (1 / p.toReal) := by
  have h : 0 < p.toReal := ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hp)) hf
  simp only [coordLp, PiLp.norm_eq_sum h, Real.norm_eq_abs]

theorem coordinate_one {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    coordLp 1 x = ∑ i, |x i| := by
  simp only [coordLp, PiLp.norm_eq_of_L1, Real.norm_eq_abs]

theorem coordinate_maximum {ι : Type*} [Fintype ι] [Nonempty ι] (x : EuclideanSpace ℝ ι) :
    IsGreatest (Set.range (fun i => |x i|)) (coordLp ∞ x) := by
  obtain ⟨i,hi⟩ := Finite.exists_max fun j => |x j|
  have h (j : ι) : |x j| ≤ coordLp ∞ x :=
    PiLp.norm_apply_le (WithLp.toLp ∞ x.ofLp : PiLp ∞ (fun _ : ι => ℝ)) j
  refine ⟨⟨i,le_antisymm (h i) ?_⟩, ?_⟩
  · simp only [coordLp, PiLp.norm_eq_ciSup, Real.norm_eq_abs]
    exact ciSup_le hi
  · rintro _ ⟨j,rfl⟩
    exact h j

end BanditRL.OnlineConvex

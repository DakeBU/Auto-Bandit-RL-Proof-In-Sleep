/-
Orabona, arXiv:1912.13213v10, Algorithm 13.3 and Theorem 13.9 (PDF p.227).
The real Euclidean space supplies the pairing. The norm on the underlying
function is the maximum absolute coordinate. The vector loss need only
admit the supplied global support at each prediction. It can couple coordinates.
-/
import BanditRLProof.OnlineKTOCO
import Mathlib.Analysis.InnerProductSpace.PiL2

open Finset BanditRL.OnlineConvex BanditRL.OnlineLearning
namespace BanditRL.OnlineKT
noncomputable section
variable {d : ℕ}

/-- One scalar learner per coordinate, each starting with the full endowment. -/
def ktVectorPredict (ε L : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => ktPredict ε L (fun j => g j i) t)

/-- Changing current and future feedback cannot affect this prediction. -/
theorem ktVectorPredict_past (ε L : ℝ) (g g' : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (h : ∀ j < t, g j = g' j) :
    ktVectorPredict ε L g t = ktVectorPredict ε L g' t := by
  ext i
  exact ktPredict_past ε L (fun j => g j i) (fun j => g' j i) t
    (fun j hj => congrArg (fun v : EuclideanSpace ℝ (Fin d) => v i) (h j hj))

/-- Algorithm 13.3, with zero-based array indices. -/
theorem ktVectorPredict_update (ε L : ℝ) (g : ℕ → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (i : Fin d) :
    ktVectorPredict ε L g t i =
      -(∑ j ∈ range t, g j i) / (((t : ℝ) + 1) * L) *
        (ε - ∑ j ∈ range t, g j i / L * ktVectorPredict ε L g j i) := by
  exact ktPredict_update ε L (fun j => g j i) t

private theorem coord_abs_le (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |v i| ≤ ‖v.ofLp‖ := by
  simpa only [Real.norm_eq_abs] using norm_le_pi_norm v.ofLp i

-- Apply the scalar theorem to the linear surrogate, never to a slice of the vector loss.
private theorem linear_coordinate_regret (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (g : ℕ → ℝ) (T : ℕ) (hb : ∀ t < T, |g t| ≤ L) (u : ℝ) :
    ∑ t ∈ range T, (ktPredict ε L g t - u) * g t ≤
      |u| * L * Real.sqrt (2 * (T : ℝ) *
        Real.log (1 + Real.exp 1 * |u| * (T : ℝ) / ε)) + ε * L := by
  by_cases hT : T = 0
  · subst T
    simpa using (mul_pos hε hL).le
  let f := fun (t : ℕ) (x : ℝ) => x * g t
  have hg (t : ℕ) (_ : t < T) : g t ∈ SourceSubdifferential
      (fun x => (f t x : EReal)) (ktPredict ε L g t) := by
    intro y
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    change ktPredict ε L g t * g t + (y - ktPredict ε L g t) * g t ≤ y * g t
    exact le_of_eq (by ring)
  have hs := ktPredict_regret ε L hε hL f g T (by omega) hg hb u
  unfold comparatorRegret at hs
  simp only [sub_mul, sum_sub_distrib]
  exact hs

/-- Theorem 13.9. Both comparator estimates hold on the same play sequence. -/
theorem ktVectorPredict_regret (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L)
    (loss : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ)
    (hg : ∀ t < T, g t ∈ SourceSubdifferential
      (fun x => (loss t x : EReal)) (ktVectorPredict ε L g t))
    (hb : ∀ t < T, ‖(g t).ofLp‖ ≤ L) :
    ∀ u : EuclideanSpace ℝ (Fin d),
      let B := L * (∑ i, |u i| * Real.sqrt (2 * (T : ℝ) *
        Real.log (1 + Real.exp 1 * |u i| * (T : ℝ) / ε))) + (d : ℝ) * ε * L
      comparatorRegret loss (ktVectorPredict ε L g) u T ≤ B ∧
        B ≤ (∑ i, |u i|) * L * Real.sqrt (2 * (T : ℝ) *
          Real.log (1 + Real.exp 1 * ‖u.ofLp‖ * (T : ℝ) / ε)) + (d : ℝ) * ε * L := by
  intro u
  let r := fun a : ℝ => Real.sqrt (2 * (T : ℝ) *
    Real.log (1 + Real.exp 1 * a * (T : ℝ) / ε))
  constructor
  · unfold comparatorRegret
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ t ∈ range T, ∑ i, (ktVectorPredict ε L g t i - u i) * g t i := by
        apply sum_le_sum
        intro t ht
        have hs := hg t (mem_range.mp ht) u
        rw [← EReal.coe_add, EReal.coe_le_coe_iff, PiLp.inner_apply] at hs
        change loss t (ktVectorPredict ε L g t) +
          ∑ i, (u i - ktVectorPredict ε L g t i) * g t i ≤ loss t u at hs
        have he : (∑ i, (ktVectorPredict ε L g t i - u i) * g t i) =
            -(∑ i, (u i - ktVectorPredict ε L g t i) * g t i) := by
          rw [← sum_neg_distrib]
          exact sum_congr rfl fun i _ => by ring
        rw [he]
        linarith only [hs]
      _ = ∑ i, ∑ t ∈ range T, (ktVectorPredict ε L g t i - u i) * g t i := sum_comm
      _ ≤ ∑ i, (|u i| * L * r |u i| + ε * L) := by
        apply sum_le_sum
        intro i _
        exact linear_coordinate_regret ε L hε hL (fun t => g t i) T
          (fun t ht => (coord_abs_le (g t) i).trans (hb t ht)) (u i)
      _ = _ := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]
        rw [← mul_assoc (d : ℝ) ε L]
        congr 1
        apply sum_congr rfl
        intro i _
        change |u i| * L * r |u i| = L * (|u i| * r |u i|)
        ring
  · have hr (i : Fin d) : r |u i| ≤ r ‖u.ofLp‖ := by
      apply Real.sqrt_le_sqrt
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.log_le_log (by positivity)
      gcongr
      exact coord_abs_le u i
    refine add_le_add ?_ le_rfl
    calc
      _ ≤ L * ∑ i, |u i| * r ‖u.ofLp‖ := by
        apply mul_le_mul_of_nonneg_left _ hL.le
        exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i) (abs_nonneg _)
      _ = _ := by
        rw [← sum_mul]
        change L * ((∑ i, |u i|) * r ‖u.ofLp‖) = (∑ i, |u i|) * L * r ‖u.ofLp‖
        ring

end
end BanditRL.OnlineKT

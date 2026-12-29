import BanditRLProof.RL.LogBatch
import Mathlib.Data.Real.Sqrt

/-!
Agarwal et al., June 27, 2026. Corollary 8.13, p. 104. Invert the two-logarithm numerical
radius for the V loss of one support with an explicit prefactor.
-/

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- Numerical V radius at a supplied common prefactor, weight bound, action count and support size. -/
def supportRadius (K W : ℝ) (A s m : ℕ) (p : ℝ) : ℝ :=
  K * Real.sqrt (((s:ℝ)*Real.log (1 + A*W*m) +
    s*Real.log (Real.exp 1*m*A) + Real.log (1/p))/m)

/-- Integer batch threshold for the two-logarithm V radius and an upper bound on the confidence cost. -/
def supportBatch (K W : ℝ) (A s : ℕ) (ε R : ℝ) : ℕ :=
  logBatch K (2*s) ((1+A*W)*Real.exp 1*A) ε R

theorem support_radius :
  ∀ (K W : ℝ) (A s m : ℕ) (ε p R : ℝ),
    0 ≤ K → 0 ≤ W → 0 < A → 0 < s → 0 < ε → 0 < p → p < 1 →
    Real.log (1/p) ≤ R → supportBatch K W A s ε R ≤ m →
      0 < m ∧ supportRadius K W A s m p ≤ ε := by
  intro K W A s m ε p R hk hw ha hs he hp hp' hr hm
  let b := (1 + (A:ℝ)*W)*Real.exp 1*A
  have ha' : 1 ≤ (A:ℝ) := by exact_mod_cast ha
  have h1 : 1 ≤ 1 + (A:ℝ)*W := le_add_of_nonneg_right (by positivity)
  have h2 : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr zero_le_one
  have hb : 1 ≤ b := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h1 h2) ha'
  have hl := Real.log_nonneg ((one_le_div hp).mpr hp'.le)
  obtain ⟨hm',hu⟩ := log_batch K (2*s) b ε R m (by positivity) hb he (hl.trans hr) hm
  have h3 : 1 ≤ (m:ℝ) := by exact_mod_cast hm'
  have hl₁ : 1 + A*W*m ≤ b*m := by
    calc
      _ ≤ (1 + (A:ℝ)*W)*m := by linarith
      _ ≤ b*m := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (le_mul_of_one_le_right (by positivity) h2).trans
          (le_mul_of_one_le_right (by positivity) ha')
  have hl₂ : Real.exp 1 * m * A ≤ b*m := by
    unfold b
    rw [mul_right_comm _ (m:ℝ),mul_assoc (1 + (A:ℝ)*W)]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) h1) (by positivity)
  have hg₁ := Real.log_le_log (by positivity) hl₁
  have hg₂ := Real.log_le_log (by positivity) hl₂
  have h₁ := Real.log_nonneg (show 1 ≤ 1 + A*W*m by
    apply le_add_of_nonneg_right; positivity)
  have h₂ := Real.log_nonneg (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h2 h3) ha')
  refine ⟨hm',le_of_sq_le_sq ?_ he.le⟩
  unfold supportRadius
  rw [mul_pow,Real.sq_sqrt (by positivity),← mul_div_assoc]
  apply (div_le_iff₀ (by positivity : 0 < (m:ℝ))).mpr
  apply le_trans _ hu
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg K)
  linarith only [hr,mul_le_mul_of_nonneg_left hg₁ (Nat.cast_nonneg s),
    mul_le_mul_of_nonneg_left hg₂ (Nat.cast_nonneg s)]

end BanditRLProof.RL.BellmanRank

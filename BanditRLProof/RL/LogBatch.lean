import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Ring

/-!
Agarwal et al., June 27, 2026. A numerical step for Corollary 8.13, p. 104. Give an integer
batch lower bound without an occurrence of the unknown size under a logarithm.
-/

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- Sufficient integer batch size for a logarithmic sample inequality at the requested tolerance. -/
def logBatch (K a b ε R : ℝ) : ℕ :=
  let u := max 1 (2*K^2*a/ε^2)
  ⌈u*(1 + Real.log (b*u)) + 2*K^2*R/ε^2⌉₊

theorem log_batch :
  ∀ (K a b ε R : ℝ) (m : ℕ), 0 ≤ a → 1 ≤ b → 0 < ε → 0 ≤ R →
    logBatch K a b ε R ≤ m →
    0 < m ∧ K^2*(a*Real.log (b*m) + R) ≤ ε^2*m := by
  intro K a b ε R m ha hb he hr hm
  let u := max 1 (2*K^2*a/ε^2)
  have hu : 1 ≤ u := le_max_left _ _
  have hu' := zero_lt_one.trans_le hu
  have hb' := zero_lt_one.trans_le hb
  have hl := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hb hu)
  have hsize : u*(1+Real.log (b*u)) + 2*K^2*R/ε^2 ≤ m := Nat.le_of_ceil_le hm
  have hm' : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) hsize
  have hscale : 2*K^2*a ≤ u*ε^2 :=
    (div_le_iff₀ (by positivity : 0 < ε^2)).mp (le_max_right _ _)
  have ht : Real.log (b*m) ≤ Real.log (b*u) + (m:ℝ)/u := by
    have hx := Real.log_le_sub_one_of_pos (div_pos hm' hu')
    rw [Real.log_div hm'.ne' hu'.ne'] at hx
    rw [Real.log_mul hb'.ne' hm'.ne',Real.log_mul hb'.ne' hu'.ne']
    linarith
  have hprod := mul_le_mul_of_nonneg_right hscale
    (show 0 ≤ Real.log (b*u) + (m:ℝ)/u by positivity)
  have hx := mul_le_mul_of_nonneg_right ht (show 0 ≤ 2*K^2*a by positivity)
  have hy := mul_le_mul_of_nonneg_right hsize (sq_nonneg ε)
  rw [add_mul,div_mul_cancel₀ _ (by positivity : ε^2 ≠ 0)] at hy
  rw [mul_add (u*ε^2),show u*ε^2*((m:ℝ)/u) = ε^2*m by field_simp] at hprod
  refine ⟨by exact_mod_cast hm',?_⟩
  linarith only [hy,hx,hprod,mul_nonneg hu'.le (sq_nonneg ε)]

end BanditRLProof.RL.BellmanRank

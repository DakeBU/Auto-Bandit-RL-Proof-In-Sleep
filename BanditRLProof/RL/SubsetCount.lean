import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Agarwal et al., June 27, 2026. Sparse feature selection after Lemma A.20, p. 199. Count the indices and
bound their logarithm by isolating a single nonnegative binomial term.
-/

open Filter

noncomputable section

namespace BanditRLProof.RL.UniformLoss

/-- The family of all s-element subsets of the D coordinate indices. -/
def choices (D s : ℕ) : Finset (Finset (Fin D)) :=
  Finset.powersetCard s Finset.univ

theorem binomial_term (D s : ℕ) (hs : s ≤ D) (x : ℝ) (hx : 0 ≤ x) :
    x^s * (D.choose s:ℝ) ≤ (x+1)^D := by
  rw [add_pow]
  have hmem : s ∈ Finset.range (D+1) := Finset.mem_range.mpr (by omega)
  simpa using Finset.single_le_sum
    (f := fun k => x^k * 1^(D-k) * (D.choose k:ℝ)) (fun _ _ => by positivity) hmem

theorem count_subsets :
  ∀ (D s : ℕ), 0 < s → s ≤ D →
    (choices D s).Nonempty ∧ (choices D s).card = D.choose s ∧
    Real.log ((choices D s).card : ℝ) ≤ s * Real.log (Real.exp 1 * D / s) := by
  intro D s hs hD
  have hcard : (choices D s).card = D.choose s := by
    simp [choices, Finset.card_powersetCard]
  have hn := Nat.choose_pos hD
  have hd : 0 < D := lt_of_lt_of_le hs hD
  refine ⟨Finset.card_pos.mp (hcard.symm ▸ hn),hcard,?_⟩
  rw [hcard]
  let x : ℝ := (s:ℝ)/D
  have hx : 0 < x := by unfold x; positivity
  have hlog := Real.log_le_log (by positivity) (binomial_term D s hD x hx.le)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hlog
  have hbound : (D:ℝ) * Real.log (x+1) ≤ s := by
    have hh : Real.log (x+1) ≤ x := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < x+1)]
    apply (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg D)).trans
    unfold x
    rw [mul_div_cancel₀ _ (by positivity : (D:ℝ) ≠ 0)]
  rw [show Real.exp 1 * D / s = Real.exp 1 * x⁻¹ by unfold x; field_simp,
    Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_inv]
  linarith

end BanditRLProof.RL.UniformLoss

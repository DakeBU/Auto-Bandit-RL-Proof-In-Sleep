import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
Agarwal et al., June 27, 2026. Separate parameter analysis for Theorem 8.6, p. 100. A positive
upper rate can decrease with sample size and still have a jump in confidence.
-/

open Filter
open scoped Topology

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- A confidence-dependent upper rate indexed by the proposed positive round multiplier. -/
def jumpRate (c : ℝ) (m : ℕ) (p : ℝ) : ℝ :=
  let N := ⌈2*c⌉₊
  (if 1/2 ≤ p*N then (Real.exp (N/c))⁻¹ else 1) / (max m 1 : ℕ)

theorem rate_jump :
  ∀ c : ℝ, 0 < c →
    (∀ m p, 0 < jumpRate c m p) ∧ (∀ m, Antitone (jumpRate c m)) ∧
      ∀ p, Antitone (fun m => jumpRate c m p) ∧
        Tendsto (fun m => jumpRate c m p) atTop (𝓝 0) := by
  intro c hc
  let N := ⌈2*c⌉₊
  let a := fun p : ℝ => if 1/2 ≤ p*N then (Real.exp (N/c))⁻¹ else 1
  have ha (p) : 0 < a p := by unfold a; split <;> positivity
  have hm (m : ℕ) : 0 < (max m 1 : ℕ) := by omega
  refine ⟨?_,?_,?_⟩
  · intro m p
    exact div_pos (ha p) (by exact_mod_cast hm m)
  · intro m p q hpq
    apply div_le_div_of_nonneg_right _ (by positivity)
    change a q ≤ a p
    unfold a
    have h : p*N ≤ q*N := mul_le_mul_of_nonneg_right hpq (by positivity)
    split_ifs with hq hp hp
    · exact le_rfl
    · exact inv_le_one_of_one_le₀ (Real.one_le_exp_iff.mpr (by positivity))
    · exact (hq (hp.trans h)).elim
    · exact le_rfl
  · intro p
    constructor
    · intro m n hmn
      exact div_le_div_of_nonneg_left (ha p).le (by exact_mod_cast hm m)
        (by exact_mod_cast max_le_max hmn (le_refl 1))
    · apply (tendsto_const_div_atTop_nhds_zero_nat (a p)).congr'
      filter_upwards [eventually_ge_atTop 1] with n hn
      unfold jumpRate
      rw [max_eq_left hn]

end BanditRLProof.RL.BellmanRank

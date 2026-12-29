import BanditRLProof.Algorithms.StochasticGradientBanditAudit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 111-113.
Example 9.1 and equation (9.1). The existing action probabilities converge to any deterministic table along an explicit sequence of logits.
-/

open Filter Topology Finset
open BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

def favor {S A : Type*} [DecidableEq A] (u : S → A) (n : ℕ) (s : S) (a : A) : ℝ :=
  Real.log ((if a = u s then (n:ℝ) else 0) + 1)

theorem action_law {A : Type*} [Fintype A] [Nonempty A] (z : A → ℝ) :
    (∀ a, softmaxProbability z a = Real.exp (z a) / (∑ b, Real.exp (z b))) ∧
    (∀ a, 0 < softmaxProbability z a) ∧ (∑ a, softmaxProbability z a) = 1 := by
  exact ⟨fun _ => rfl, softmaxProbability_pos z, softmaxProbability_sum z⟩

theorem favor_limit {S A : Type*} [Fintype A] [DecidableEq A] (u : S → A) :
    Tendsto (fun n : ℕ => fun s a => softmaxProbability (favor u n s) a) atTop
      (𝓝 (fun s a => if a = u s then (1:ℝ) else 0)) := by
  refine tendsto_pi_nhds.mpr fun s => tendsto_pi_nhds.mpr fun a => ?_
  haveI : Nonempty A := ⟨a⟩
  let m : ℝ := Fintype.card A
  have hm : 0 < m := by
    unfold m
    exact_mod_cast (Fintype.card_pos (α := A))
  have num (n : ℕ) (b : A) :
      Real.exp (favor u n s b) = (if b = u s then (n:ℝ) else 0) + 1 := by
    unfold favor
    rw [Real.exp_log]
    split <;> positivity
  have den (n : ℕ) : softmaxDenominator (favor u n s) = n + m := by
    unfold softmaxDenominator
    simp only [num, sum_add_distrib]
    simp [m]
  have ha : Tendsto (fun n : ℕ => (n:ℝ) + m) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right hm.le) tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n : ℕ => ((n:ℝ) + m)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ha
  by_cases h : a = u s
  · have he (n : ℕ) : softmaxProbability (favor u n s) a =
        1 - (m - 1) * ((n:ℝ) + m)⁻¹ := by
      rw [softmaxProbability, num, den, if_pos h]
      have hp : (n:ℝ) + m ≠ 0 := by positivity
      field_simp
      ring
    simp only [he, if_pos h]
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      ((tendsto_const_nhds (x := m - 1)).mul hi)
  · simpa only [softmaxProbability, num, den, if_neg h, zero_add, one_div] using hi

theorem deterministic_in_closure {S A : Type*} [Fintype A] [DecidableEq A] (u : S → A) :
    (fun s a => if a = u s then (1:ℝ) else 0) ∈
      closure (Set.range (fun θ : S → A → ℝ => fun s a => softmaxProbability (θ s) a)) := by
  exact mem_closure_of_tendsto (favor_limit u) (Eventually.of_forall fun n => ⟨favor u n, rfl⟩)

end BanditRLProof.PolicyGradient

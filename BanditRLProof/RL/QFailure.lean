import BanditRLProof.RL.FiniteLoss
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Agarwal et al., June 27, 2026. A counterexample to the numerical Q-loss bound of Lemma A.19(1), pp. 197–198.
The signed residual is minus a binary reward. A single action attains the maximum.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

noncomputable section

namespace BanditRLProof.RL.UniformLoss

/-- Linear Q residual with a supremum over next actions. A nonempty finite action set gives a maximum. -/
def qLoss {S A : Type*} {d : ℕ} (φ : S → A → EuclideanSpace ℝ (Fin d))
    (r : S → A → ℝ) (u v : EuclideanSpace ℝ (Fin d)) (z : S × A × S) : ℝ :=
  u.ofLp ⬝ᵥ (φ z.1 z.2.1).ofLp - r z.1 z.2.1 - ⨆ a, v.ofLp ⬝ᵥ (φ z.2.2 a).ofLp

theorem small_radius :
    3 * Real.sqrt (2 * Real.log (1 + 4 * (1/1000)) + Real.log (1 / (99/100))) < 1/2 := by
  have ha := Real.log_le_sub_one_of_pos (show 0 < (1:ℝ) + 4 * (1/1000) by norm_num)
  have hb := Real.log_le_sub_one_of_pos (show 0 < (1:ℝ) / (99/100) by norm_num)
  have ht : Real.sqrt (2 * Real.log (1 + 4 * (1/1000)) + Real.log (1 / (99/100))) < 1/6 :=
    (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1/6)).mpr (by linarith)
  linarith

theorem q_failure :
  let ν : Measure (Bool × Unit × Bool) :=
    (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (false,(),false) + Measure.dirac (true,(),false))
  let φ := fun (_ : Bool) (_ : Unit) => (0 : EuclideanSpace ℝ (Fin 1))
  let r := fun (s : Bool) (_ : Unit) => if s then (1:ℝ) else 0
  let W : ℝ := 1/1000
  let p : ℝ := 99/100
  let b := 3 * Real.sqrt (2 * Real.log (1 + 4 * W) + Real.log (1/p))
  IsProbabilityMeasure ν ∧ (∀ s a, ‖φ s a‖ ≤ 1) ∧ (∀ s a, r s a ∈ Icc 0 1) ∧
    (∀ (u : EuclideanSpace ℝ (Fin 1)) s a, |u.ofLp ⬝ᵥ (φ s a).ofLp| ≤ 1) ∧
    (∫ z, qLoss φ r 0 0 z ∂ν) = -(1/2) ∧ b < 1/2 ∧
    Measure.pi (fun _ : Fin 1 => ν)
      {D | ∀ u v, ‖u‖ ≤ W → ‖v‖ ≤ W → deviation ν (qLoss φ r u v) D ≤ b} = 0 := by
  intro ν φ r W p b
  have hprob : IsProbabilityMeasure ν := by
    constructor
    simp only [ν,Measure.smul_apply,smul_eq_mul,Measure.add_apply,measure_univ]
    rw [one_add_one_eq_two,ENNReal.inv_mul_cancel (by norm_num) (by simp)]
  have hf (z : Bool × Unit × Bool) : qLoss φ r 0 0 z = -(r z.1 z.2.1) := by
    simp [qLoss,φ]
  have hmean : (∫ z, qLoss φ r 0 0 z ∂ν) = -(1/2) := by
    unfold ν
    rw [integral_smul_measure,integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac,integral_dirac,hf,hf]
    norm_num [r]
  have hb : b < 1/2 := small_radius
  refine ⟨hprob,by simp [φ],?_,by simp [φ],hmean,hb,?_⟩
  · intro s a
    cases s <;> simp [r]
  rw [show {D : Fin 1 → Bool × Unit × Bool | ∀ u v, ‖u‖ ≤ W → ‖v‖ ≤ W →
    deviation ν (qLoss φ r u v) D ≤ b} = ∅ from ?_,measure_empty]
  apply eq_empty_iff_forall_notMem.mpr
  intro D he
  have hx := he 0 0 (by norm_num [W]) (by norm_num [W])
  have heq : deviation ν (qLoss φ r 0 0) D = 1/2 := by
    unfold deviation
    rw [hmean,Fin.sum_univ_one,hf]
    cases h : (D 0).1 <;> norm_num [r,h]
  exact hb.not_ge (heq ▸ hx)

end BanditRLProof.RL.UniformLoss

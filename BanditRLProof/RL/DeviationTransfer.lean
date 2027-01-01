import BanditRLProof.RL.FiniteLoss

/-!
Agarwal et al., June 27, 2026. An explicit transfer step for Lemma A.19(1), p. 198.
Replacing one integrable loss by another costs an empirical and a population term.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

noncomputable section

namespace BanditRLProof.RL.UniformLoss

theorem deviation_transfer :
  ∀ {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]
    {m : ℕ} (D : Fin m → Z) (f g : Z → ℝ) (b : ℝ),
    0 < m → 0 ≤ b → Integrable f ν → Integrable g ν →
    (∀ z, |f z - g z| ≤ b) → deviation ν f D ≤ deviation ν g D + 2*b := by
  intro Z mz ν prob m D f g b hm _ hf hg hb
  have hpop := norm_integral_le_of_norm_le_const (μ := ν) (f := fun z => f z - g z)
    (C := b) (Filter.Eventually.of_forall fun z => by simpa using hb z)
  rw [integral_sub hf hg,Real.norm_eq_abs,probReal_univ,mul_one] at hpop
  have havg : |(∑ i, f (D i)) / (m:ℝ) - (∑ i, g (D i)) / (m:ℝ)| ≤ b := by
    rw [← sub_div,← Finset.sum_sub_distrib,abs_div,abs_of_pos (by positivity : (0:ℝ)<m)]
    apply (div_le_iff₀ (by positivity : (0:ℝ)<m)).mpr
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum fun i _ => hb (D i)).trans
    simp [mul_comm]
  unfold deviation
  have h (a c x y : ℝ) (h1 : |a-c| ≤ b) (h2 : |x-y| ≤ b) :
      |a-x| ≤ |c-y| + 2*b := by
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [le_abs_self (c-y),neg_le_abs (c-y)]
  exact h _ _ _ _ havg hpop

end BanditRLProof.RL.UniformLoss

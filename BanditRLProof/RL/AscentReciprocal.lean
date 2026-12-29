import BanditRLProof.RL.AscentRow

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, p. 121.
Derived one-step bounds on reciprocal action weights under bounded positive row updates.
-/

open Filter Topology Finset
open BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem reciprocal_exp_step (x q : ℝ) :
    Real.exp (-(x+q)) * q ≤ Real.exp (-x) - Real.exp (-(x+q)) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp q) (Real.exp_pos (-(x+q))).le
  rw [← Real.exp_add, show -(x+q)+q = -x by ring] at h
  linarith

theorem row_step_range {A : Type*} [Fintype A] [Nonempty A] (z b : A → ℝ) (c : ℝ) (u M : ℝ)
    (hc : c ∈ Set.Icc 0 u) (hM : 0 ≤ M) (hb : ∀ a, |b a| ≤ M) (i : A) :
    |c * (softmaxProbability z i * b i)| ≤ u * M := by
  classical
  rw [abs_mul, abs_mul, abs_of_nonneg hc.1, abs_of_nonneg (softmaxProbability_nonneg z i)]
  have hi := (mul_le_mul (softmaxProbability_le_one z i) (hb i)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  exact (mul_le_mul_of_nonneg_left hi hc.1).trans (mul_le_mul_of_nonneg_right hc.2 hM)

theorem row_reciprocal_growth {A : Type*} [Fintype A] [Nonempty A] (z b : A → ℝ) (c : ℝ) (u M : ℝ)
    (hc : c ∈ Set.Icc 0 u) (hM : 0 ≤ M) (hb : ∀ a, |b a| ≤ M) (i : A) :
    Real.exp (-ascentRow z b c i) - Real.exp (-z i) ≤
      (Real.exp (u*M) * (u*M)) / softmaxDenominator z := by
  let q := c * (softmaxProbability z i * b i)
  have hq : |q| ≤ u * M := row_step_range z b c u M hc hM hb i
  have hu := hc.1.trans hc.2
  have hd := softmaxDenominator_pos z
  have he : Real.exp (-(z i+q)) ≤ Real.exp (-z i) * Real.exp (u*M) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [(abs_le.mp hq).1]
  have hf : -q ≤ softmaxProbability z i * (u*M) := by
    have hh := mul_le_mul_of_nonneg_left (neg_le_abs (b i)) hc.1
    have hg := mul_le_mul hc.2 (hb i) (abs_nonneg _) hu
    have ha := mul_le_mul_of_nonneg_left (hh.trans hg) (softmaxProbability_nonneg z i)
    dsimp [q]
    linarith
  change Real.exp (-(z i+q)) - Real.exp (-z i) ≤ _
  calc
    _ ≤ Real.exp (-(z i+q)) * -q := by linarith [reciprocal_exp_step (z i) q]
    _ ≤ Real.exp (-(z i+q)) * (softmaxProbability z i * (u*M)) :=
      mul_le_mul_of_nonneg_left hf (Real.exp_pos _).le
    _ ≤ Real.exp (-z i) * Real.exp (u*M) * (softmaxProbability z i * (u*M)) :=
      mul_le_mul_of_nonneg_right he (mul_nonneg (softmaxProbability_nonneg _ _) (by positivity))
    _ = _ := by
      rw [Real.exp_neg, softmaxProbability]
      field_simp

theorem row_reciprocal_drop {A : Type*} [Fintype A] [Nonempty A] (z b : A → ℝ) (c : ℝ) (l u M δ : ℝ)
    (hl : 0 < l) (hδ : 0 < δ) (hc : c ∈ Set.Icc l u)
    (hM : 0 ≤ M) (hb : ∀ a, |b a| ≤ M) (i : A) (hi : δ ≤ b i) :
    (Real.exp (-(u*M)) * (l*δ)) / softmaxDenominator z ≤
      Real.exp (-z i) - Real.exp (-ascentRow z b c i) := by
  let q := c * (softmaxProbability z i * b i)
  have hq : |q| ≤ u * M := row_step_range z b c u M ⟨hl.le.trans hc.1,hc.2⟩ hM hb i
  have hd := softmaxDenominator_pos z
  have hp := softmaxProbability_pos z i
  have he : Real.exp (-z i) * Real.exp (-(u*M)) ≤ Real.exp (-(z i+q)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [(abs_le.mp hq).2]
  have hf : softmaxProbability z i * (l*δ) ≤ q := by
    have ha := mul_le_mul_of_nonneg_left (mul_le_mul hc.1 hi hδ.le (hl.le.trans hc.1)) hp.le
    dsimp [q]
    linarith
  change _ ≤ Real.exp (-z i) - Real.exp (-(z i+q))
  calc
    _ = Real.exp (-z i) * Real.exp (-(u*M)) * (softmaxProbability z i * (l*δ)) := by
      rw [Real.exp_neg (z i), softmaxProbability]
      field_simp
    _ ≤ Real.exp (-(z i+q)) * q := mul_le_mul he hf (by positivity) (Real.exp_pos _).le
    _ ≤ _ := reciprocal_exp_step (z i) q

end BanditRLProof.PolicyGradient

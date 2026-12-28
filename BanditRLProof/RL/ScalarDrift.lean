import BanditRLProof.RL.ScalarTestPolicy
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 5, auxiliary analysis for Theorem 5.5, pp. 67–68.
Obtain both residual identities by testing the raw prediction error against a function of the observed balance.
-/

open MeasureTheory Filter Topology
noncomputable section
namespace BanditRLProof.RL.FixedPrior

def driftWeight (b e v s : ℝ) : ℝ :=
  if |s| < b then e*Real.exp (-v*(e*s)) else 0

def observedMean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (m a l h b : ℝ) (S Z : Ω → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Measurable f → (∃ K : ℝ, ∀ s, |f s| ≤ K) →
    Integrable (fun ω => f (S ω)*(Z ω-m*scalarAction a l h b (S ω))) μ ∧
    (∫ ω, f (S ω)*(Z ω-m*scalarAction a l h b (S ω)) ∂μ) = 0

theorem weight_measurable (b e v : ℝ) :
    Measurable (driftWeight b e v) := by
  unfold driftWeight
  apply Measurable.ite (measurableSet_lt measurable_id.abs measurable_const)
  · fun_prop
  · exact measurable_const

theorem weight_bound (b e v s : ℝ) (he : |e| = 1) (hv : 0 ≤ v) :
    |driftWeight b e v s| ≤ Real.exp (v*b) := by
  unfold driftWeight
  split_ifs with ht
  · rw [abs_mul,he,one_mul,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    have hu : -(e*s) ≤ b := (neg_le_abs _).trans (by simpa [abs_mul,he] using ht.le)
    linarith only [mul_le_mul_of_nonneg_left hu hv]
  · rw [abs_zero]
    exact (Real.exp_pos _).le

theorem tested_identity (m a l h b s z e v : ℝ) (he : |e| = 1)
    (ho : e*(m*a) = |m*a|) :
    Real.exp (-v*(e*s))*testResidual b |m*a| (e*s) (e*z) =
      driftWeight b e v s * (z-m*scalarAction a l h b s) := by
  have ha : |e*s| = |s| := by rw [abs_mul,he,one_mul]
  simp only [testResidual,ha,driftWeight,scalarAction]
  rw [← ho]
  split_ifs <;> ring

theorem projected_drift {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (m a l h b e v : ℝ) (S Z : Ω → ℝ) (he : |e| = 1)
    (ho : e*(m*a) = |m*a|) (hv : 0 ≤ v) (hm : observedMean μ m a l h b S Z) :
    Integrable (fun ω => Real.exp (-v*(e*S ω)) *
      testResidual b |m*a| (e*S ω) (e*Z ω)) μ ∧
    (∫ ω, Real.exp (-v*(e*S ω)) * testResidual b |m*a| (e*S ω) (e*Z ω) ∂μ) = 0 := by
  simp only [tested_identity m a l h b _ _ e v he ho]
  exact hm _ (weight_measurable b e v) ⟨_,fun s => weight_bound b e v s he hv⟩

end BanditRLProof.RL.FixedPrior

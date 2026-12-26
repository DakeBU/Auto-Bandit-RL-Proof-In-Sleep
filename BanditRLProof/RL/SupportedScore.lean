import BanditRLProof.RL.PolicyDerivative
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 112–114.
The positive-mass score is a log derivative. Its extension by zero recovers the derivative of every action probability, including an absent action at an ambient minimum.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace BanditRLProof.PolicyGradient

def supportedScore {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (π : Θ → Kernel S A) (θ : Θ) (x : S × A) : Θ →L[ℝ] ℝ :=
  if (π θ x.1).real {x.2} = 0 then 0 else fderiv ℝ (fun u => Real.log ((π u x.1).real {x.2})) θ

theorem score_on_support {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (π : Θ → Kernel S A) [∀ u, IsMarkovKernel (π u)] (θ : Θ) (x : S × A) (L : Θ →L[ℝ] ℝ)
    (hd : HasFDerivAt (fun u => (π u x.1).real {x.2}) L θ) (hp : 0 < (π θ x.1).real {x.2}) :
    HasFDerivAt (fun u => Real.log ((π u x.1).real {x.2})) (supportedScore π θ x) θ ∧
      supportedScore π θ x = ((π θ x.1).real {x.2})⁻¹ • L := by
  have h := hd.log hp.ne'
  rw [supportedScore, if_neg hp.ne', h.fderiv]
  exact ⟨h, rfl⟩

theorem zero_entry_derivative {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (π : Θ → Kernel S A) [∀ u, IsMarkovKernel (π u)] (θ : Θ) (x : S × A) (L : Θ →L[ℝ] ℝ)
    (hd : HasFDerivAt (fun u => (π u x.1).real {x.2}) L θ) (hz : (π θ x.1).real {x.2} = 0) :
    L = 0 := by
  have h : IsLocalMin (fun u => (π u x.1).real {x.2}) θ := by
    refine Eventually.of_forall fun u => ?_
    exact hz.trans_le measureReal_nonneg
  exact h.hasFDerivAt_eq_zero hd

theorem score_recovers_entry {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (π : Θ → Kernel S A) [∀ u, IsMarkovKernel (π u)] (θ : Θ) (x : S × A) (L : Θ →L[ℝ] ℝ)
    (hd : HasFDerivAt (fun u => (π u x.1).real {x.2}) L θ) :
    (π θ x.1).real {x.2} • supportedScore π θ x = L := by
  rcases eq_or_lt_of_le (measureReal_nonneg (μ := π θ x.1) (s := {x.2})) with h | h
  · rw [← h, zero_smul, zero_entry_derivative π θ x L hd h.symm]
  · rw [(score_on_support π θ x L hd h).2, smul_inv_smul₀ h.ne']

end BanditRLProof.PolicyGradient

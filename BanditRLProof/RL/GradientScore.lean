import BanditRLProof.RL.ScoreReturn
import BanditRLProof.RL.BinaryPolicyScore
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 112–114.
Real Hilbert gradient of the supported action score. At a positive entry this vector is the log gradient. At an absent action use its zero extension. The average vector vanishes in every row.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace BanditRLProof.PolicyGradient

def scoreVector {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (π : Θ → Kernel S A) (θ : Θ) (x : S × A) : Θ :=
  (InnerProductSpace.toDual ℝ Θ).symm (supportedScore π θ x)

theorem log_gradient {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (π : Θ → Kernel S A) [∀ u, IsMarkovKernel (π u)] (θ : Θ) (x : S × A)
    (hd : DifferentiableAt ℝ (fun u => (π u x.1).real {x.2}) θ)
    (hp : 0 < (π θ x.1).real {x.2}) :
    HasGradientAt (fun u => Real.log ((π u x.1).real {x.2})) (scoreVector π θ x) θ := by
  exact hasFDerivAt_iff_hasGradientAt.mp
    (score_on_support π θ x _ hd.hasFDerivAt hp).1

theorem score_vector_absent {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (π : Θ → Kernel S A) [∀ u, IsMarkovKernel (π u)] (θ : Θ) (x : S × A) (hz : (π θ x.1).real {x.2} = 0) :
    scoreVector π θ x = 0 := by
  simp [scoreVector, supportedScore, hz]

theorem vector_center {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype A] [MeasurableSingletonClass A]
    {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (π : Θ → Kernel S A) [∀ u, IsMarkovKernel (π u)] (θ : Θ)
    (hd : ∀ x : S × A, DifferentiableAt ℝ (fun u => (π u x.1).real {x.2}) θ) (s : S) :
    ∑ a, (π θ s).real {a} • scoreVector π θ (s,a) = 0 := by
  have h := supported_center π θ (fun x => fderiv ℝ
    (fun u => (π u x.1).real {x.2}) θ) (fun x => (hd x).hasFDerivAt) s
  apply (InnerProductSpace.toDual ℝ Θ).injective
  simpa [scoreVector, map_sum, map_smulₛₗ] using h

end BanditRLProof.PolicyGradient

import BanditRLProof.RL.SupportedScore

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 112–114.
The finite row sums to one. Differentiation gives a zero sum of entry derivatives, hence a zero probability mean of the supported score.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace BanditRLProof.PolicyGradient

theorem derivative_row {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype A] [MeasurableSingletonClass A]
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (π : Θ → Kernel S A) [∀ u, IsMarkovKernel (π u)] (θ : Θ)
    (D : S × A → Θ →L[ℝ] ℝ)
    (hd : ∀ x, HasFDerivAt (fun u => (π u x.1).real {x.2}) (D x) θ) (s : S) :
    ∑ a, D (s,a) = 0 := by
  have h := HasFDerivAt.fun_sum (u := univ)
    (A := fun a u => (π u s).real {a}) (A' := fun a => D (s,a))
    (fun a _ => hd (s,a))
  have e : (fun u => ∑ a, (π u s).real {a}) = (fun _ => (1:ℝ)) := by
    funext u
    simp
  rw [e] at h
  exact h.unique (hasFDerivAt_const _ _)

theorem supported_center {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype A] [MeasurableSingletonClass A]
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (π : Θ → Kernel S A) [∀ u, IsMarkovKernel (π u)] (θ : Θ)
    (D : S × A → Θ →L[ℝ] ℝ)
    (hd : ∀ x, HasFDerivAt (fun u => (π u x.1).real {x.2}) (D x) θ) (s : S) :
    ∑ a, (π θ s).real {a} • supportedScore π θ (s,a) = 0 := by
  refine Eq.trans (sum_congr rfl ?_) (derivative_row π θ D hd s)
  intro a _
  exact score_recovers_entry π θ (s,a) _ (hd (s,a))

end BanditRLProof.PolicyGradient

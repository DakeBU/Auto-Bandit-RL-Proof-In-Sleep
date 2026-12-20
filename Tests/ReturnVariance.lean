import BanditRLProof.RL.ReturnVariance

open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL
namespace Tests.VarianceScope
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π]
    {r : S × A → ℝ} {γ : ℝ}

theorem equality_iff (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 < γ) (hlt : γ < 1) (x : S × A) :
    returnVariance P π r γ x = varianceRhs P π r γ x ↔
      (∫ s, selectionVariance P π r γ s ∂P x) = 0 := by
  rw [total_spread P π hr hγ.le hlt]
  simp [hγ.ne']

theorem point_mass (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (f : S → A) (x : S × A) :
    let ρ := Kernel.deterministic f (measurable_of_countable f)
    returnVariance P ρ r γ x = varianceRhs P ρ r γ x :=
  (variance_results P (Kernel.deterministic f (measurable_of_countable f)) r γ hr hγ hlt).2.2 f x

end Tests.VarianceScope

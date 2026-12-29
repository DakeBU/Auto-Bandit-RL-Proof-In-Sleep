import BanditRLProof.RL.OccupationContinuity

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 112–113.
A continuous multiplier suffices when a differentiable factor vanishes. Apply this to a policy probability increment multiplied by a varying state mass and a fixed action value.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace BanditRLProof.PolicyGradient

theorem vanishing_product {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (f g : Θ → ℝ) (θ : Θ) (L : Θ →L[ℝ] ℝ)
    (hf : ContinuousAt f θ) (hg : HasFDerivAt g L θ) (hz : g θ = 0) :
    HasFDerivAt (fun u => f u * g u) (f θ • L) θ := by
  have ht : Tendsto (fun u => f u - f θ) (𝓝 θ) (𝓝 0) := by
    simpa using hf.tendsto.sub (tendsto_const_nhds (x := f θ))
  have ha := ((Asymptotics.isLittleO_one_iff ℝ).2 ht).mul_isBigO hg.isBigO_sub.norm_right
  simp only [one_mul] at ha
  rw [hasFDerivAt_iff_isLittleO]
  refine (ha.of_norm_right.add (hg.isLittleO.const_mul_left (f θ))).congr_left ?_
  intro u
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, hz]
  ring

theorem weighted_increment {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (μ : Measure S) [IsProbabilityMeasure μ]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (π : Θ → Kernel S A) [∀ u, IsMarkovKernel (π u)] (θ : Θ)
    (D : S × A → Θ →L[ℝ] ℝ)
    (hd : ∀ x, HasFDerivAt (fun u => (π u x.1).real {x.2}) (D x) θ) (x : S × A) :
    HasFDerivAt (fun u => visits (planMass P γ μ (π u)) x.1 *
      (((π u x.1).real {x.2} - (π θ x.1).real {x.2}) * actionValue P (π θ) r γ x))
      ((visits (planMass P γ μ (π θ)) x.1 * actionValue P (π θ) r γ x) • D x) θ := by
  have hc (s) (a) : ContinuousAt (fun u => (π u s).real {a}) θ := (hd (s,a)).continuousAt
  have hv := visits_continuous P μ γ hγ hlt π θ hc x.1
  rw [(stationary_consistency P (π θ) hr hγ hlt).2 x]
  have hg := ((hd x).sub_const ((π θ x.1).real {x.2})).mul_const
    (r x + γ * ∫ s, stateValue P (π θ) r γ s ∂P x)
  rw [← smul_smul]
  exact vanishing_product _ _ θ _ hv hg (by simp)

end BanditRLProof.PolicyGradient

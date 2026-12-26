import BanditRLProof.RL.EpisodeIntegrability

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 112–114.
Transfer the path bound to the norm of the bias in the finite stationary policy model. The expected estimator converges to the objective gradient. The shorter printed order is a separate question.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace BanditRLProof.PolicyGradient

theorem episode_bias {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (μ : Measure S) [IsProbabilityMeasure μ]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (π : Θ → Kernel S A) [∀ u, IsMarkovKernel (π u)] (θ : Θ)
    (hd : ∀ x : S × A, DifferentiableAt ℝ (fun u => (π u x.1).real {x.2}) θ)
    (M : ℝ) (hM : 0 ≤ M) (hw : ∀ x, ‖scoreVector π θ x‖ ≤ M) (T : ℕ) :
    let ν := paths (transition P (π θ)) (choose (π θ) ∘ₘ μ)
    ‖gradient (fun u => expected (transition P (π u)) (choose (π u) ∘ₘ μ) r γ) θ -
      ∫ ω, episodeVector r γ (scoreVector π θ) T ω ∂ν‖ ≤
      γ ^ T * M / (1 - γ)^2 + (T:ℝ) * (γ ^ T * M / (1 - γ)) := by
  intro ν
  obtain ⟨hi,h⟩ := lemma_9_5 P μ γ hγ hlt r hr π θ hd
  have ht := episode_integrable ν r γ (scoreVector π θ) T
  rw [← h,← integral_sub hi ht]
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ := ν)
    (f := fun ω => (∑' t : ℕ, γ^t • (futurePay r γ t ω • scoreVector π θ (ω t))) -
      episodeVector r γ (scoreVector π θ) T ω)
    (C := γ ^ T * M / (1 - γ)^2 + (T:ℝ) * (γ ^ T * M / (1 - γ)))
    (Eventually.of_forall fun ω => episode_path_bound r γ hr hγ hlt
      (scoreVector π θ) M hM hw T ω)

theorem episode_gradient_limit {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (μ : Measure S) [IsProbabilityMeasure μ]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (π : Θ → Kernel S A) [∀ u, IsMarkovKernel (π u)] (θ : Θ)
    (hd : ∀ x : S × A, DifferentiableAt ℝ (fun u => (π u x.1).real {x.2}) θ) :
    let ν := paths (transition P (π θ)) (choose (π θ) ∘ₘ μ)
    Tendsto (fun T : ℕ => ∫ ω, episodeVector r γ (scoreVector π θ) T ω ∂ν) atTop
      (𝓝 (gradient (fun u => expected (transition P (π u)) (choose (π u) ∘ₘ μ) r γ) θ)) := by
  intro ν
  let M := ∑ x, ‖scoreVector π θ x‖
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hw (x) : ‖scoreVector π θ x‖ ≤ M :=
    Finset.single_le_sum (f := fun x => ‖scoreVector π θ x‖)
      (fun _ _ => norm_nonneg _) (mem_univ x)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun T => ?_) (episode_decay γ M hγ hlt)
  rw [norm_sub_rev]
  exact episode_bias P μ γ hγ hlt r hr π θ hd M hM hw T

end BanditRLProof.PolicyGradient

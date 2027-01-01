import BanditRLProof.RL.FutureReturn

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 112–114.
Test one transition on a prefix event and integrate the difference between the shifted return and the value from a fresh start.
-/

open MeasureTheory ProbabilityTheory Preorder Filter
open MeasureTheory.Filtration
open BanditRLProof.DiscountedRL

noncomputable section
namespace BanditRLProof.PolicyGradient

theorem prefix_transition {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    (K : Kernel X X) [IsMarkovKernel K] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (B : ℝ) (hf : ∀ x, ‖f x‖ ≤ B) (t : ℕ)
    (D : Set (ℕ → X)) (hD : MeasurableSet[piLE (X := fun _ : ℕ => X) t] D) :
    (∫ ω in D, f (ω (t + 1)) ∂paths K μ) =
      ∫ ω in D, (∫ y, f y ∂K (ω t)) ∂paths K μ := by
  rw [piLE_eq_comap_frestrictLe] at hD
  obtain ⟨U, hu, rfl⟩ := hD
  let L := (i : Finset.Iic t) → X
  let j : (ℕ → X) → L × X := fun ω => (frestrictLe t ω, ω (t + 1))
  have mj : Measurable j := (measurable_frestrictLe t).prodMk (measurable_pi_apply _)
  let ν := paths K μ
  let ρ := ν.map (frestrictLe t)
  have law : ρ ⊗ₘ nextStep K t = ν.map j :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
  let g : L × X → ℝ := fun z => f z.2
  have mg : Measurable g := (measurable_of_countable f).comp measurable_snd
  have hi : Integrable g (ρ ⊗ₘ nextStep K t) := by
    rw [law]
    exact Integrable.of_bound mg.aestronglyMeasurable B (Eventually.of_forall fun z => hf z.2)
  have h := Measure.setIntegral_compProd (μ := ρ) (κ := nextStep K t) hu
    (MeasurableSet.univ (α := X)) hi.integrableOn
  rw [law, setIntegral_map (hu.prod MeasurableSet.univ) mg.aestronglyMeasurable
    mj.aemeasurable] at h
  simp only [Measure.restrict_univ] at h
  have hm : Measurable (fun a : L => ∫ y, g (a, y) ∂nextStep K t a) :=
    measurable_of_countable _
  unfold ρ at h
  rw [setIntegral_map hu hm.aestronglyMeasurable
    (measurable_frestrictLe t).aemeasurable] at h
  have he : j ⁻¹' (U ×ˢ (Set.univ : Set X)) = frestrictLe t ⁻¹' U := by
    ext ω
    exact and_iff_left (Set.mem_univ _)
  rw [he] at h
  exact h

theorem residual_step {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    (K : Kernel X X) [IsMarkovKernel K] (μ : Measure X) [IsProbabilityMeasure μ]
    (r : X → ℝ) (γ : ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (t : ℕ)
    (D : Set (ℕ → X)) (hD : MeasurableSet[piLE (X := fun _ : ℕ => X) t] D) :
    (∫ ω in D, futurePay r γ t ω - fromPoint K r γ (ω t) ∂paths K μ) =
      γ * ∫ ω in D, futurePay r γ (t + 1) ω - fromPoint K r γ (ω (t + 1)) ∂paths K μ := by
  let q := fromPoint K r γ
  let u := fun x => ∫ y, q y ∂K x
  have b : ∀ x, ‖q x‖ ≤ (1 - γ)⁻¹ := by
    intro x
    rw [Real.norm_of_nonneg (point_bounds K hr hγ hlt x).1]
    exact (point_bounds K hr hγ hlt x).2
  have iq : Integrable (fun ω : ℕ → X => q (ω (t + 1))) (paths K μ) :=
    Integrable.of_bound ((measurable_of_countable q).comp
      (measurable_pi_apply _)).aestronglyMeasurable _ (Eventually.of_forall fun ω => b _)
  have iu : Integrable (fun ω : ℕ → X => u (ω t)) (paths K μ) := by
    apply Integrable.of_bound ((measurable_of_countable u).comp
      (measurable_pi_apply _)).aestronglyMeasurable ((1 - γ)⁻¹)
    filter_upwards with ω
    simpa [u] using norm_integral_le_of_norm_le_const (μ := K (ω t)) (Eventually.of_forall b)
  have ig := (future_control r γ (measurable_of_countable r) hr hγ hlt (paths K μ) (t+1)).2.2
  have he : (fun ω : ℕ → X => futurePay r γ t ω - q (ω t)) =
      fun ω => γ * (futurePay r γ (t+1) ω - u (ω t)) := by
    funext ω
    dsimp [u, q]
    rw [future_step r γ hr hγ hlt, point_step K hr hγ hlt]
    ring
  rw [he, integral_const_mul, integral_sub ig.integrableOn iu.integrableOn,
    integral_sub ig.integrableOn iq.integrableOn, prefix_transition K μ q _ b t D hD]

end BanditRLProof.PolicyGradient

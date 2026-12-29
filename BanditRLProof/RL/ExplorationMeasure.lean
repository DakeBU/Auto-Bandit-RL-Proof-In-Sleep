import BanditRLProof.RL.UniformMatch
import BanditRLProof.RL.ErrorObservations

/-!
Agarwal et al., June 27, 2026. Equation (8.3), p. 99. Change the joint law of the
roll-in state, uniform action and successor by a density on the first two coordinates.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory ENNReal

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- Triples from a roll-in state and a fresh uniform action followed by the true kernel. -/
def explorationLaw {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype A] [Nonempty A] (M : Model S A) (μ : Measure S) (h : ℕ)
    (π : ℕ → S → A) : Measure ((S × A) × S) :=
  ((stateLaw M μ π h).prod (uniformActions A)) ⊗ₘ M.P h

/-- Inverse uniform mass at an action agreeing with the selector at the recorded state. -/
def propensityWeight {S A : Type*} [Fintype A] (h : ℕ) (ρ : ℕ → S → A)
    (z : (S × A) × S) : ℝ≥0∞ := matchMass (ρ h z.1.1) z.1.2

theorem weight_measurable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype A] (h : ℕ) (ρ : ℕ → S → A)
    (hr : Measurable (ρ h)) : Measurable (propensityWeight h ρ) := by
  exact (measurable_of_countable (fun x : A × A => matchMass x.1 x.2)).comp
    ((hr.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst))

theorem exploration_measure :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ]
    (h : ℕ) (π ρ : ℕ → S → A),
    (∀ i, Measurable (π i)) → Measurable (ρ h) →
    IsProbabilityMeasure (explorationLaw M μ h π) ∧
    Measurable (propensityWeight h ρ) ∧
    (∀ z, propensityWeight h ρ z < ∞) ∧
    (explorationLaw M μ h π).withDensity (propensityWeight h ρ) = observationLaw M μ h π ρ := by
  intro S A _ _ _ _ _ M μ _ h π ρ hp hr
  have hw := weight_measurable h ρ hr
  haveI := (occupancy_laws M μ π hp h).1
  haveI : IsProbabilityMeasure (uniformActions A) := by unfold uniformActions; infer_instance
  haveI : IsProbabilityMeasure ((stateLaw M μ π h).map (fun s => (s,ρ h s))) :=
    Measure.isProbabilityMeasure_map (measurable_id.prodMk hr).aemeasurable
  refine ⟨by unfold explorationLaw; infer_instance,hw,fun z => match_finite _ _,?_⟩
  apply Measure.ext_of_lintegral
  intro F hF
  have hG : Measurable (propensityWeight h ρ * F) := hw.mul hF
  unfold explorationLaw observationLaw
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hF,Measure.lintegral_compProd hG,
    Measure.lintegral_compProd hF,lintegral_prod _
      (hG.lintegral_kernel_prod_right' (κ := M.P h)).aemeasurable,
    lintegral_map (g := fun s => (s,ρ h s)) (hF.lintegral_kernel_prod_right' (κ := M.P h)) (measurable_id.prodMk hr)]
  apply lintegral_congr
  intro s
  calc
    _ = ∫⁻ a, matchMass (ρ h s) a *
          (∫⁻ y, F ((s,a),y) ∂M.P h (s,a)) ∂uniformActions A := by
      apply lintegral_congr
      intro a
      exact lintegral_const_mul (f := fun y => F ((s,a),y)) (matchMass (ρ h s) a)
        (hF.comp (measurable_const.prodMk measurable_id))
    _ = _ := (uniform_match (ρ h s)).2.2 (fun a => ∫⁻ y, F ((s,a),y) ∂M.P h (s,a))

end BanditRLProof.RL.BellmanRank

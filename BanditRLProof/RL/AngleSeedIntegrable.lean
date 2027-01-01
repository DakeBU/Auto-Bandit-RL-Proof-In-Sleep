import BanditRLProof.RL.AngleSeedMeasurable

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Exchange the integrals over parameters and a separate random seed.
-/

open Finset MeasureTheory
noncomputable section
namespace BanditRLProof.RL.AngularLower

theorem seed_risk_integrable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (A : Ω → List Bool → Fin m → ℝ) (ha : ∀ h, Measurable (fun ω => A ω h))
    (θ : Fin m → ℝ) (n : ℕ) : Integrable (fun ω => angleRisk (A ω) θ n) ν := by
  have h : Measurable (fun ω => angleRisk (A ω) θ n) :=
    (measurable_angle_risk A ha n).comp (measurable_id.prodMk measurable_const)
  refine (integrable_const (n:ℝ)).mono' h.aestronglyMeasurable ?_
  filter_upwards with ω
  have h₁ := angle_risk_bounds hm (A ω) θ n
  rw [Real.norm_eq_abs,abs_of_nonneg h₁.1]
  exact h₁.2

theorem joint_risk_integrable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (A : Ω → List Bool → Fin m → ℝ) (ha : ∀ h, Measurable (fun ω => A ω h))
    (n : ℕ) : Integrable (fun z : Ω × (Fin m → ℝ) => angleRisk (A z.1) z.2 n) (ν.prod (angularPrior m)) := by
  letI : IsProbabilityMeasure (angularPrior m) := angular_probability m
  refine (integrable_const (n:ℝ)).mono'
    (measurable_angle_risk A ha n).aestronglyMeasurable ?_
  filter_upwards with z
  have h := angle_risk_bounds hm (A z.1) z.2 n
  rw [Real.norm_eq_abs,abs_of_nonneg h.1]
  exact h.2

theorem seed_average_integrable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (A : Ω → List Bool → Fin m → ℝ) (ha : ∀ h, Measurable (fun ω => A ω h))
    (n : ℕ) : Integrable (fun θ => ∫ ω, angleRisk (A ω) θ n ∂ν) (angularPrior m) := by
  letI : IsProbabilityMeasure (angularPrior m) := angular_probability m
  exact (joint_risk_integrable hm ν A ha n).integral_prod_right

theorem risk_order {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (A : Ω → List Bool → Fin m → ℝ) (ha : ∀ h, Measurable (fun ω => A ω h))
    (n : ℕ) :
    (∫ θ, ∫ ω, angleRisk (A ω) θ n ∂ν ∂angularPrior m) =
      (∫ ω, ∫ θ, angleRisk (A ω) θ n ∂angularPrior m ∂ν) := by
  letI : IsProbabilityMeasure (angularPrior m) := angular_probability m
  have h := joint_risk_integrable hm ν A ha n
  exact (integral_prod_symm _ h).symm.trans (integral_prod _ h)

end BanditRLProof.RL.AngularLower

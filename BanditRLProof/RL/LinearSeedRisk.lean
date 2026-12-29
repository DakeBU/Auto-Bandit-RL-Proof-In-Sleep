import BanditRLProof.RL.LinearSignComparator
import Mathlib.Tactic

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Prove measurability in both the seed and the vector parameters.
-/

open Matrix Finset MeasureTheory
noncomputable section
namespace BanditRLProof.RL.AngularLower

theorem seed_dot {Ω : Type*} [MeasurableSpace Ω] (d : ℕ)
    (X : Ω → List Bool → Fin d → ℝ) (hX : ∀ h, Measurable (fun ω => X ω h)) (h : List Bool) :
    Measurable (fun z : Ω × (Fin d → ℝ) => z.2 ⬝ᵥ X z.1 h) := by
  unfold dotProduct
  refine Finset.measurable_sum _ fun j _ => ?_
  exact measurable_snd.eval.mul ((hX h).comp measurable_fst).eval

theorem seed_vector_mass {Ω : Type*} [MeasurableSpace Ω] (d : ℕ)
    (X : Ω → List Bool → Fin d → ℝ) (hX : ∀ h, Measurable (fun ω => X ω h)) (h : List Bool) :
    Measurable (fun z : Ω × (Fin d → ℝ) => vectorMass d (X z.1) z.2 h) := by
  induction h with
  | nil => simp only [vectorMass]; exact measurable_const
  | cons b h ih =>
    simp only [vectorMass]
    refine ih.mul ?_
    have h₁ := seed_dot d X hX h
    cases b
    · exact (measurable_const.sub h₁).div_const _
    · exact (measurable_const.add h₁).div_const _

theorem seed_vector_pay {Ω : Type*} [MeasurableSpace Ω] (d : ℕ)
    (X : Ω → List Bool → Fin d → ℝ) (hX : ∀ h, Measurable (fun ω => X ω h)) (h : List Bool) :
    Measurable (fun z : Ω × (Fin d → ℝ) => vectorPay d (X z.1) z.2 h) := by
  induction h with
  | nil => simp only [vectorPay]; exact measurable_const
  | cons b h ih =>
    simp only [vectorPay]
    exact ih.add (seed_dot d X hX h)

theorem seed_vector_risk {Ω : Type*} [MeasurableSpace Ω] (d : ℕ)
    (X : Ω → List Bool → Fin d → ℝ) (hX : ∀ h, Measurable (fun ω => X ω h)) (c : ℝ) (n : ℕ) :
    Measurable (fun z : Ω × (Fin d → ℝ) => vectorRisk d (X z.1) z.2 c n) := by
  unfold vectorRisk
  refine Finset.measurable_sum _ fun h _ => ?_
  exact (seed_vector_mass d X hX h.toList).mul
    (measurable_const.sub (seed_vector_pay d X hX h.toList))

theorem vector_mean_measurable {Ω : Type*} [MeasurableSpace Ω] (d : ℕ)
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (X : Ω → List Bool → Fin d → ℝ) (hX : ∀ h, Measurable (fun ω => X ω h)) (n : ℕ) :
    Measurable (fun w => ∫ ω, vectorRisk d (X ω) w (1/2) n ∂ν) := by
  exact ((seed_vector_risk d X hX (1/2) n).stronglyMeasurable.integral_prod_left'
    (μ := ν)).measurable

end BanditRLProof.RL.AngularLower

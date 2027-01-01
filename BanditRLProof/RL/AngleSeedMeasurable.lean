import BanditRLProof.RL.AngleDeterministic
import Mathlib.Tactic

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Track the joint measurability of a rule that depends on a seed.
-/

open Finset MeasureTheory
noncomputable section
namespace BanditRLProof.RL.AngularLower

theorem measurable_circle_mean {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (A : Ω → List Bool → Fin m → ℝ) (ha : ∀ h, Measurable (fun ω => A ω h))
    (h : List Bool) :
    Measurable (fun z : Ω × (Fin m → ℝ) => circleMean (A z.1 h) z.2) := by
  unfold circleMean
  apply Measurable.div_const
  refine Finset.measurable_sum _ fun j _ => ?_
  exact (((ha h).comp measurable_fst).eval.sub measurable_snd.eval).cos

theorem measurable_angular_mass {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (A : Ω → List Bool → Fin m → ℝ) (ha : ∀ h, Measurable (fun ω => A ω h))
    (h : List Bool) :
    Measurable (fun z : Ω × (Fin m → ℝ) => angularMass (A z.1) z.2 h) := by
  induction h with
  | nil => simp only [angularMass]; exact measurable_const
  | cons b h ih =>
    simp only [angularMass]
    refine ih.mul ?_
    have h₁ := measurable_circle_mean A ha h
    cases b
    · exact (measurable_const.sub h₁).div_const _
    · exact (measurable_const.add h₁).div_const _

theorem measurable_angular_gap {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (A : Ω → List Bool → Fin m → ℝ) (ha : ∀ h, Measurable (fun ω => A ω h))
    (t : ℕ) :
    Measurable (fun z : Ω × (Fin m → ℝ) => angularGap (A z.1) z.2 t) := by
  unfold angularGap
  refine Finset.measurable_sum _ fun h _ => ?_
  exact (measurable_angular_mass A ha h.toList).mul
    (measurable_const.sub (measurable_circle_mean A ha h.toList))

theorem measurable_angle_risk {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (A : Ω → List Bool → Fin m → ℝ) (ha : ∀ h, Measurable (fun ω => A ω h))
    (n : ℕ) :
    Measurable (fun z : Ω × (Fin m → ℝ) => angleRisk (A z.1) z.2 n) := by
  simp_rw [angle_risk_sum]
  exact Finset.measurable_sum _ fun i _ => measurable_angular_gap A ha i

end BanditRLProof.RL.AngularLower

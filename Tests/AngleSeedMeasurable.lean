import BanditRLProof.RL.AngleSeedMeasurable
import Mathlib.Tactic

open Finset MeasureTheory
noncomputable section
namespace Tests.AngleSeedMeasurableCanary

open BanditRLProof.RL.AngularLower

theorem continuous_tape (h : List Bool) :
    Measurable (fun z : ℝ × (Fin 1 → ℝ) =>
      circleMean (m:=1) (fun _ => z.1 + h.length) z.2) :=
  measurable_circle_mean (fun x : ℝ => fun k _ => x + k.length)
    (fun _ => by fun_prop) h

theorem adaptive_tape :
    Measurable (fun z : ℝ × (Fin 2 → ℝ) =>
      angularMass (fun k _ => if k = [] then z.1 else -z.1) z.2 [true,false]) := by
  apply measurable_angular_mass (fun x : ℝ => fun k _ => if k = [] then x else -x)
  intro k
  by_cases hk : k = [] <;> simp [hk] <;> fun_prop

theorem gap_tape (t : ℕ) :
    Measurable (fun z : ℝ × (Fin 1 → ℝ) => angularGap (fun _ _ => z.1) z.2 t) :=
  measurable_angular_gap (fun x : ℝ => fun _ _ => x) (fun _ => by fun_prop) t

theorem seed_zero (n : ℕ) :
    Measurable (fun z : ℝ × (Fin 0 → ℝ) => angleRisk (fun _ _ => z.1) z.2 n) :=
  measurable_angle_risk (fun x : ℝ => fun _ _ => x) (fun _ => by fun_prop) n

end Tests.AngleSeedMeasurableCanary

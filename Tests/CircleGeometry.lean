import BanditRLProof.RL.CircleGeometry
import Mathlib.Tactic

open Finset
noncomputable section
namespace Tests.CircleGeometryCanary

open BanditRLProof.RL.AngularLower

theorem aligned_pair (θ : Fin 2 → ℝ) : circleMean θ θ = 1/2 :=
  circle_aligned (by decide) θ

theorem opposite_block : circleMean (fun _ : Fin 1 => Real.pi) (fun _ => 0) = -1/2 := by
  simp [circleMean]

theorem three_bounded (a θ : Fin 3 → ℝ) : |circleMean a θ| ≤ 1/2 :=
  circle_mean_abs (by decide) a θ

theorem orthogonal_pair : circleMean (fun _ : Fin 2 => Real.pi/2) (fun _ => 0) = 0 := by
  simp [circleMean]

theorem flat_tangent (θ : Fin 1 → ℝ) :
    ∑ j, Real.sin (θ j - θ j)^2 ≤ 0 := by
  have h := circle_tangent_budget (m:=1) (by decide) θ θ
  rw [circle_aligned (by decide), sub_self, mul_zero] at h
  exact h

theorem coordinate_sign (θ : Fin 1 → ℝ) :
    HasDerivAt (fun z => circleMean (fun _ => Real.pi/2) (Function.update θ 0 z)) (1/2) 0 := by
  simpa using circle_coordinate_derivative (fun _ => Real.pi/2) θ 0 0

theorem second_endpoint (a θ : Fin 2 → ℝ) :
    circleMean a (Function.update θ 1 (2*Real.pi)) = circleMean a (Function.update θ 1 0) :=
  circle_period_endpoints a θ 1

end Tests.CircleGeometryCanary

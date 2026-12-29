import BanditRLProof.RL.CircleTransport
import Mathlib.Tactic

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Average the suboptimality and squared sine terms over sign histories.
-/

open Finset
noncomputable section
namespace BanditRLProof.RL.AngularLower

def angularGap {m : ℕ} (A : List Bool → Fin m → ℝ) (θ : Fin m → ℝ) (t : ℕ) : ℝ :=
  ∑ h : List.Vector Bool t, angularMass A θ h.toList * (1/2 - circleMean (A h.toList) θ)

def angularSpread {m : ℕ} (A : List Bool → Fin m → ℝ) (θ : Fin m → ℝ) (t : ℕ) : ℝ :=
  ∑ h : List.Vector Bool t, angularMass A θ h.toList *
    ∑ j, Real.sin (A h.toList j - θ j)^2

theorem angular_gap_range {m : ℕ} (hm : 0 < m) (A : List Bool → Fin m → ℝ)
    (θ : Fin m → ℝ) (t : ℕ) : angularGap A θ t ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · refine sum_nonneg fun h _ => mul_nonneg (angular_mass_pos hm A θ _).le ?_
    exact sub_nonneg.mpr (abs_le.mp (circle_mean_abs hm _ _)).2
  · refine le_trans ?_ (angular_mass_one A θ t).le
    apply sum_le_sum
    intro h _
    exact mul_le_of_le_one_right (angular_mass_pos hm A θ h.toList).le
      (by linarith only [(abs_le.mp (circle_mean_abs hm (A h.toList) θ)).1])

theorem angular_spread_le {m : ℕ} (hm : 0 < m) (A : List Bool → Fin m → ℝ)
    (θ : Fin m → ℝ) (t : ℕ) : angularSpread A θ t ≤ 4*m*angularGap A θ t := by
  unfold angularSpread angularGap
  rw [mul_sum]
  refine sum_le_sum fun h _ => ?_
  rw [mul_left_comm (4*(m:ℝ))]
  exact mul_le_mul_of_nonneg_left (circle_tangent_budget hm _ _) (angular_mass_pos hm A θ _).le

theorem angular_cosine_sum {m : ℕ} (hm : 0 < m) (A : List Bool → Fin m → ℝ)
    (θ : Fin m → ℝ) (t : ℕ) :
    (∑ h : List.Vector Bool t, ∑ j, Real.cos (A h.toList j - θ j) * angularMass A θ h.toList) =
      (m:ℝ) - 2*m*angularGap A θ t := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  unfold angularGap
  conv_rhs =>
    lhs
    rw [← mul_one (m:ℝ),← angular_mass_one A θ t]
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun h _ => ?_
  rw [← sum_mul]
  unfold circleMean
  field_simp
  ring

theorem gap_continuous {m : ℕ} (A : List Bool → Fin m → ℝ) (t : ℕ) :
    Continuous (fun θ => angularGap A θ t) := by
  unfold angularGap
  refine continuous_finset_sum _ fun h _ => ?_
  exact (angular_mass_continuous _ _).mul (continuous_const.sub (continuous_circle _))

theorem spread_continuous {m : ℕ} (A : List Bool → Fin m → ℝ) (t : ℕ) :
    Continuous (fun θ => angularSpread A θ t) := by
  unfold angularSpread
  refine continuous_finset_sum _ fun h _ => ?_
  exact (angular_mass_continuous _ _).mul (by fun_prop)

end BanditRLProof.RL.AngularLower

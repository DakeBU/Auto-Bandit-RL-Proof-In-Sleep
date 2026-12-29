import BanditRLProof.RL.AnglePathRisk

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Control the averaged gap, information and mixed term.
-/

open Finset MeasureTheory
noncomputable section
namespace BanditRLProof.RL.AngularLower

theorem averaged_gap_range {m : ℕ} (hm : 0 < m) (A : List Bool → Fin m → ℝ) (t : ℕ) :
    (∫ θ, angularGap A θ t ∂angularPrior m) ∈ Set.Icc (0:ℝ) 1 := by
  letI : IsProbabilityMeasure (angularPrior m) := angular_probability m
  constructor
  · exact integral_nonneg fun θ => (angular_gap_range hm A θ t).1
  · have h := integral_mono (angular_integrable (gap_continuous A t))
      (integrable_const (1:ℝ)) (fun θ => (angular_gap_range hm A θ t).2)
    simpa using h

theorem averaged_spread_le {m : ℕ} (hm : 0 < m) (A : List Bool → Fin m → ℝ) (t : ℕ) :
    (∫ θ, angularSpread A θ t ∂angularPrior m) ≤
      4*m*(∫ θ, angularGap A θ t ∂angularPrior m) := by
  rw [← integral_const_mul]
  exact integral_mono (angular_integrable (spread_continuous A t))
    ((angular_integrable (gap_continuous A t)).const_mul _)
    (fun θ => angular_spread_le hm A θ t)

theorem averaged_info_start {m : ℕ} (A : List Bool → Fin m → ℝ) :
    (∫ θ, angularInfo A θ 0 ∂angularPrior m) = 0 := by
  simp [angular_info_start]

theorem averaged_info_step {m : ℕ} (hm : 0 < m) (A : List Bool → Fin m → ℝ) (t : ℕ) :
    3*m*((∫ θ, angularInfo A θ (t+1) ∂angularPrior m) -
      (∫ θ, angularInfo A θ t ∂angularPrior m)) ≤ 4*(∫ θ, angularGap A θ t ∂angularPrior m) := by
  have h₁ := angular_integrable (info_continuous hm A (t+1))
  have h₀ := angular_integrable (info_continuous hm A t)
  rw [← integral_sub h₁ h₀, ← integral_const_mul, ← integral_const_mul]
  exact integral_mono ((h₁.sub h₀).const_mul _)
    ((angular_integrable (gap_continuous A t)).const_mul _)
    (fun θ => angular_info_step hm A θ t)

theorem averaged_young {m : ℕ} (hm : 0 < m) (A : List Bool → Fin m → ℝ) (t n : ℕ) :
    2*Real.sqrt n*m*((m:ℝ)-2*m*(∫ θ, angularGap A θ t ∂angularPrior m)) ≤
      (n:ℝ)*(∫ θ, angularSpread A θ t ∂angularPrior m) +
      (m:ℝ)^2*(∫ θ, angularInfo A θ t ∂angularPrior m) := by
  have hv := (angular_integrable (spread_continuous A t)).const_mul (n:ℝ)
  have hj := (angular_integrable (info_continuous hm A t)).const_mul ((m:ℝ)^2)
  rw [← averaged_alignment hm, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul, ← integral_add hv hj]
  apply integral_mono ((angular_integrable (mixed_continuous hm A t)).const_mul _) (hv.add hj)
  intro θ
  have h := angular_mixed_le hm A θ t (Real.sqrt n)
  rw [Real.sq_sqrt (Nat.cast_nonneg n)] at h
  exact h

end BanditRLProof.RL.AngularLower

import BanditRLProof.RL.AngleSeedIntegrable

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Transfer the lower bound to strategies represented by an independent seed.
-/

open Finset MeasureTheory
noncomputable section
namespace BanditRLProof.RL.AngularLower

theorem random_angle_rate {Ω : Type*} [MeasurableSpace Ω] (d n : ℕ)
    (hd : 2 ≤ d) (hn : 1 ≤ n) (ht : (d:ℝ)^2 ≤ 16*n)
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (A : Ω → List Bool → Fin (d/2) → ℝ) (ha : ∀ h, Measurable (fun ω => A ω h)) :
    (d:ℝ)*Real.sqrt n/20 ≤ (∫ θ, ∫ ω, angleRisk (A ω) θ n ∂ν ∂angularPrior (d/2)) := by
  have hm : 0 < d/2 := by omega
  letI : IsProbabilityMeasure (angularPrior (d/2)) := angular_probability (d/2)
  rw [risk_order hm ν A ha n]
  have h := (joint_risk_integrable hm ν A ha n).integral_prod_left
  have r := integral_mono (integrable_const ((d:ℝ)*Real.sqrt n/20)) h
    (fun ω => angle_model_rate d n hd hn ht (A ω))
  simpa using r

theorem random_angle_book_constant {Ω : Type*} [MeasurableSpace Ω] (d n : ℕ)
    (hd : 2 ≤ d) (hn : max (256:ℝ) ((d:ℝ)^2/16) ≤ n)
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (A : Ω → List Bool → Fin (d/2) → ℝ) (ha : ∀ h, Measurable (fun ω => A ω h)) :
    (d:ℝ)*Real.sqrt n/2500 ≤ (∫ θ, ∫ ω, angleRisk (A ω) θ n ∂ν ∂angularPrior (d/2)) := by
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp hn
  have hn' : 1 ≤ n := by exact_mod_cast (show (1:ℝ) ≤ n by linarith only [h₀])
  refine le_trans ?_ (random_angle_rate d n hd hn' (by linarith only [h₁]) ν A ha)
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)

end BanditRLProof.RL.AngularLower

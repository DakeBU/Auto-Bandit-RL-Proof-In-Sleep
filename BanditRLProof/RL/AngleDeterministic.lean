import BanditRLProof.RL.AngleMoments

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Combine the integrated inequalities for a fixed deterministic rule.
-/

open Finset MeasureTheory
noncomputable section
namespace BanditRLProof.RL.AngularLower

theorem angle_integrated {m : ℕ} (A : List Bool → Fin m → ℝ) (n : ℕ) :
    (∫ θ, angleRisk A θ n ∂angularPrior m) =
      ∑ i ∈ range n, ∫ θ, angularGap A θ i ∂angularPrior m := by
  simp_rw [angle_risk_sum]
  exact integral_finset_sum _ fun i _ => angular_integrable (gap_continuous A i)

theorem angle_model_rate (d n : ℕ) (hd : 2 ≤ d) (hn : 1 ≤ n) (ht : (d:ℝ)^2 ≤ 16*n)
    (A : List Bool → Fin (d/2) → ℝ) :
    (d:ℝ)*Real.sqrt n/20 ≤ ∫ θ, angleRisk A θ n ∂angularPrior (d/2) := by
  have hm : 0 < d/2 := by omega
  rw [angle_integrated]
  exact angular_rate d n ((d/2:ℕ):ℝ) hd hn ht rfl
    (fun i => ∫ θ, angularGap A θ i ∂angularPrior (d/2))
    (fun i => ∫ θ, angularSpread A θ i ∂angularPrior (d/2))
    (fun i => ∫ θ, angularInfo A θ i ∂angularPrior (d/2))
    (fun i _ => (averaged_gap_range hm A i).1)
    (fun i _ => averaged_spread_le hm A i) (averaged_info_start A)
    (fun i _ => averaged_info_step hm A i)
    (fun i _ => averaged_young hm A i n)

end BanditRLProof.RL.AngularLower

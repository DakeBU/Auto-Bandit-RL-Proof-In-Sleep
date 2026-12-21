import BanditRLProof.OnlineEntropicLeader
open Set Finset BanditRL.OnlineGamma BanditRLProof.StochasticGradientBandit BanditRL.OnlineLearning.Leader
noncomputable section
open BanditRL.OnlineEntropy.KLBoundary
namespace Tests.EntropicLeaderCanary

theorem normal_component :
    let ℓ := fun z : Fin 2 → ℝ => 3 * ∑ j, z j
    let g := fun _ : Fin 2 => (3:ℝ)
    (∀ x ∈ nonnegativeMassSimplex 2 1, ℓ x = 3) ∧
    (∀ x y, ℓ x - ℓ y = ∑ j, g j * (x j-y j)) ∧
    1 < ‖g‖ ∧ 1 < (1/2 : ℝ) * ‖g‖^2 := by
  intro ℓ g
  have h : 3 ≤ ‖g‖ := by simp [g]
  refine ⟨fun x hx => ?_,fun x y => ?_,by linarith,by nlinarith⟩
  · simp only [ℓ,hx.2,mul_one]
  · simp only [ℓ,g,← Finset.mul_sum,Finset.sum_sub_distrib,mul_sub]

theorem first_uniform {d : ℕ} [NeZero d] (a : ℕ → ℝ) (g : ℕ → Fin d → ℝ) (j : Fin d) :
    egPredict a g 0 j = 1/(d:ℝ) := by
  simp [egPredict,egScores,softmaxProbability,softmaxDenominator]

theorem next_scale (g : ℕ → Fin 2 → ℝ) (j : Fin 2) :
    egScores (egScale 1 1) g 1 j = -(g 0 j) / Real.sqrt 2 := by
  norm_num [egScores,egScale]

theorem zero_bound (u : Fin 2 → ℝ) (hu : u ∈ nonnegativeMassSimplex 2 1) :
    (∑ i ∈ range 0, (egPredict (d := 2) (egScale 1 1) (fun _ => 0) i 0 - u 0)) ≤ (0:ℝ) := by
  have h := anytime_entropy (d := 2) 1 1 (fun _ => 0) (fun _ x => x 0) 0
    (by norm_num) (by norm_num) (by simp) (by simp) u hu
  simpa only [Nat.cast_zero,Real.sqrt_zero,mul_zero,zero_mul] using h.2.2

end Tests.EntropicLeaderCanary

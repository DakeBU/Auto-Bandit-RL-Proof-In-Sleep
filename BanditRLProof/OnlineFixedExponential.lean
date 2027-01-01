import BanditRLProof.OnlineWeightedLeader
import Mathlib.Tactic

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, pp. 79–81.
Recover the uniform start and normalized update from the shared softmax scores.
-/

open Finset BanditRL.OnlineGamma BanditRLProof.StochasticGradientBandit

noncomputable section

namespace BanditRL.OnlineEntropy.KLBoundary

theorem eg_fixed_initial {d : ℕ} (η : ℝ) (g : ℕ → Fin d → ℝ) (j : Fin d) :
    egPredict (fun _ => η⁻¹) g 0 j = 1 / (d : ℝ) := by
  simp [egPredict,egScores,softmaxProbability,softmaxDenominator]

theorem eg_fixed_prefix {d : ℕ} (η : ℝ) (g b : ℕ → Fin d → ℝ)
    (t : ℕ) (he : ∀ i < t, g i = b i) :
    egPredict (fun _ => η⁻¹) g t = egPredict (fun _ => η⁻¹) b t := by
  unfold egPredict
  congr 1
  funext j
  have h : (∑ i ∈ range t, g i j) = ∑ i ∈ range t, b i j :=
    sum_congr rfl fun i hi => congrFun (he i (mem_range.mp hi)) j
  simp only [egScores,h]

theorem eg_fixed_step {d : ℕ} [NeZero d] (η : ℝ) (g : ℕ → Fin d → ℝ)
    (t : ℕ) (j : Fin d) :
    egPredict (fun _ => η⁻¹) g (t+1) j =
      egPredict (fun _ => η⁻¹) g t j * Real.exp (-η * g t j) /
        ∑ i, egPredict (fun _ => η⁻¹) g t i * Real.exp (-η * g t i) := by
  let a := fun _ : ℕ => η⁻¹
  have h (i : Fin d) :
      Real.exp (egScores a g (t+1) i) =
        Real.exp (egScores a g t i) * Real.exp (-η * g t i) := by
    rw [← Real.exp_add]
    simp only [a,egScores,sum_range_succ,div_inv_eq_mul]
    congr 1
    ring
  change softmaxProbability (egScores a g (t+1)) j =
    softmaxProbability (egScores a g t) j * Real.exp (-η * g t j) /
      ∑ i, softmaxProbability (egScores a g t) i * Real.exp (-η * g t i)
  simp only [softmaxProbability,softmaxDenominator,h,div_mul_eq_mul_div,← sum_div]
  exact (div_div_div_cancel_right₀ (softmaxDenominator_pos (egScores a g t)).ne' _ _).symm

end BanditRL.OnlineEntropy.KLBoundary

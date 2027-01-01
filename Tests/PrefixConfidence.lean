import BanditRLProof.RL.PrefixConfidence

open Matrix BanditRLProof.OFUL
open BanditRLProof.RL.StageConfidence

namespace Tests.PrefixConfidenceCanary

theorem zero_prefix (a : Fin 1 → ℝ) :
    let V := Matrix.scalar (Fin 1) (1:ℝ)
    let x := fun (_ : ℕ) (_ : Unit) => (1 : Fin 1 → ℝ)
    let z := fun (_ : ℕ) (_ : Unit) => (1:ℝ)
    |finiteHorizonRidgeEstimate V x z 0 () ⬝ᵥ a - (1 : Fin 1 → ℝ) ⬝ᵥ a| ≤
      radius 1 2 1 1 (1/2) 1 * confidenceWidth (V + finiteHorizonFeatureGram x 0 ()) a := by
  intro V x z
  refine prefix_confidence 2 1 1 (1/2) 1 1 x z (fun _ _ => 0) 0 () one_pos (by decide)
    le_rfl one_pos (by norm_num) (by norm_num) le_rfl (by decide) ?_ (by simp) (by simp) ?_ a
  · simp [euclideanLength,dotProduct]
  · simp [finiteHorizonNoiseScore,matrixNorm]

theorem unit_prefix (a : Fin 1 → ℝ) :
    let V := Matrix.scalar (Fin 1) (1:ℝ)
    let x := fun (_ : ℕ) (_ : Unit) => (1 : Fin 1 → ℝ)
    let z := fun (_ : ℕ) (_ : Unit) => (1:ℝ)
    |finiteHorizonRidgeEstimate V x z 2 () ⬝ᵥ a - (1 : Fin 1 → ℝ) ⬝ᵥ a| ≤
      radius 1 2 1 1 (1/2) 1 * confidenceWidth (V + finiteHorizonFeatureGram x 2 ()) a := by
  intro V x z
  refine prefix_confidence 2 1 1 (1/2) 1 1 x z (fun _ _ => 0) 2 () one_pos (by decide)
    le_rfl one_pos (by norm_num) (by norm_num) le_rfl le_rfl ?_ ?_ ?_ ?_ a
  · simp [euclideanLength,dotProduct]
  · simp [x,euclideanLength,dotProduct]
  · simp [x,z,dotProduct]
  · simp [finiteHorizonNoiseScore,matrixNorm]
    positivity

end Tests.PrefixConfidenceCanary

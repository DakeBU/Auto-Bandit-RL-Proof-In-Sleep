import BanditRLProof.RL.AngleOptimum
import Tests.AngleEmbedding
import Tests.AngleLinear
import Mathlib.Tactic

open Matrix Finset MeasureTheory
noncomputable section
namespace Tests.AngleOptimumCanary

open BanditRLProof.RL.AngularLower Tests.AngleEmbeddingCanary Tests.AngleLinearCanary

theorem all_legal (θ : Fin 1 → ℝ) (x : Fin 3 → ℝ) (hx : x ∈ pairChoices 3) :
    |pairWeight 3 θ ⬝ᵥ x| ≤ 1/2 := pair_mean_range 3 (by decide) θ x hx

theorem achieved (θ : Fin 3 → ℝ) :
    pairWeight 6 θ ⬝ᵥ pairVector 6 θ = 1/2 := (pair_top 6 (by decide) θ).2.1

theorem opposite_gap :
    pairWeight 3 (fun _ => 0) ⬝ᵥ pairVector 3 (fun _ => 0) -
      pairWeight 3 (fun _ => 0) ⬝ᵥ pairVector 3 (fun _ => Real.pi) = 1 := by
  rw [pair_separation _ (by decide)]
  norm_num [circleMean]

end Tests.AngleOptimumCanary

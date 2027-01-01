import BanditRLProof.RL.AngleLinear
import Tests.AngleEmbedding
import Mathlib.Tactic

open Matrix Finset MeasureTheory
noncomputable section
namespace Tests.AngleLinearCanary

open BanditRLProof.RL.AngularLower Tests.AngleEmbeddingCanary

theorem opposite_inner :
    pairVector 2 (fun _ => 0) ⬝ᵥ pairVector 2 (fun _ => Real.pi) = -1 := by
  rw [pair_inner]
  norm_num

theorem odd_length (a : Fin 3 → ℝ) :
    pairVector 7 a ⬝ᵥ pairVector 7 a = 3 := by
  rw [pair_length]
  norm_num

theorem scalar_zero (a : Fin 0 → ℝ) :
    pairWeight 1 a ⬝ᵥ pairVector 1 a = 0 := by
  rw [pair_linear]
  norm_num [circleMean]

theorem parameter_measurable : Measurable (pairWeight 4) :=
  (pair_weight_continuous 4).measurable

theorem negative_mean :
    pairWeight 2 (fun _ => 0) ⬝ᵥ pairVector 2 (fun _ => Real.pi) = -1/2 := by
  rw [pair_linear]
  norm_num [circleMean]

end Tests.AngleLinearCanary

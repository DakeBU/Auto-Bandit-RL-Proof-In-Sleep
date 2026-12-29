import BanditRLProof.RL.LinearSignTransition
import Tests.LinearSignRisk
import Mathlib.Tactic

open Matrix Finset MeasureTheory
noncomputable section
namespace Tests.LinearSignTransitionCanary

open BanditRLProof.RL.AngularLower Tests.LinearSignRiskCanary

theorem positive_path (θ : Fin 1 → ℝ) (h : List Bool) :
    0 < vectorMass 2 (fun _ => pairVector 2 θ) (pairWeight 2 θ) h :=
  vector_mass_pos 2 (by decide) _ (fun _ => ⟨θ,rfl⟩) _ ⟨θ,rfl⟩ h

theorem total_weight (θ a : Fin 2 → ℝ) (n : ℕ) :
    ∑ h : List.Vector Bool n,
      vectorMass 4 (fun _ => pairVector 4 a) (pairWeight 4 θ) h.toList = 1 :=
  vector_mass_one 4 (by decide) _ (fun _ => ⟨a,rfl⟩) _ ⟨θ,rfl⟩ n

theorem aligned_child (θ : Fin 1 → ℝ) (h : List Bool) :
    vectorMass 2 (fun _ => pairVector 2 θ) (pairWeight 2 θ) (false::h) /
      vectorMass 2 (fun _ => pairVector 2 θ) (pairWeight 2 θ) h = 1/4 := by
  rw [vector_mass_next 2 (by decide) (fun _ => pairVector 2 θ) (fun _ => ⟨θ,rfl⟩) (pairWeight 2 θ) ⟨θ,rfl⟩,
    (pair_top 2 (by decide) θ).2.1,sign_law_atom _ (by norm_num)]
  norm_num [BanditRLProof.FixedRegression.signMass]

theorem finite_law (θ : Fin 1 → ℝ) :
    BanditRLProof.Exp3.FiniteActionDistribution (univ : Finset (List.Vector Bool 3))
      (fun h => vectorMass 3 (fun _ => pairVector 3 θ) (pairWeight 3 θ) h.toList) :=
  vector_mass_distribution 3 (by decide) _ (fun _ => ⟨θ,rfl⟩) _ ⟨θ,rfl⟩ 3

theorem one_step_mean (θ a : Fin 1 → ℝ) (h : List Bool) :
    (∑ b, vectorMass 2 (fun _ => pairVector 2 a) (pairWeight 2 θ) (b::h) *
      BanditRLProof.FixedRegression.rewardSign b) =
      vectorMass 2 (fun _ => pairVector 2 a) (pairWeight 2 θ) h * circleMean a θ := by
  rw [vector_conditional 2 (by decide) (fun _ => pairVector 2 a) (fun _ => ⟨a,rfl⟩) (pairWeight 2 θ) ⟨θ,rfl⟩,
    pair_linear,sign_law_expectation _ (circle_mean_abs (by decide) _ _)]

end Tests.LinearSignTransitionCanary

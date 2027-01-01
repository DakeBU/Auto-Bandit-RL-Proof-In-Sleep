import BanditRLProof.RL.FittedIteration
open BanditRLProof.FixedRegression
namespace Tests.FittedCanary

noncomputable def feature (z : Unit × Bool) : Fin 2 → ℝ :=
  if z.2 then ![0,1] else ![1,0]

noncomputable def single (_h : ℕ) : Batch Unit Bool 1 where
  pair _ := ((),false)
  reward _ := 1
  next _ := ()

noncomputable def weights (c : ℝ) (h : ℕ) : Fin 2 → ℝ :=
  if h = 0 then ![1,c] else 0

theorem all_fits (c : ℝ) :
    follows (m := fun _ => 1) 1 feature single (weights c) := by
  refine ⟨by simp [weights],?_⟩
  intro h hh
  have he : h = 0 := by omega
  subst h
  intro v _
  change objective _ _ _ ≤ objective _ _ v
  have hz (s : Unit) :
      BanditRLProof.StageControl.envelope (table feature (weights c 1)) s = 0 := by
    simp [BanditRLProof.StageControl.envelope, table, weights]
  simp only [objective, targets, hz]
  simp [single, feature, weights, dotProduct, Fin.sum_univ_succ]
  positivity

theorem opposite :
    follows (m := fun _ => 1) 1 feature single (weights 0) ∧
    follows (m := fun _ => 1) 1 feature single (weights 2) ∧
    table feature (weights 0 0) ((),true) < table feature (weights 0 0) ((),false) ∧
    table feature (weights 2 0) ((),false) < table feature (weights 2 0) ((),true) := by
  refine ⟨all_fits _, all_fits _, ?_⟩
  norm_num [weights, table, feature, dotProduct, Fin.sum_univ_succ]

end Tests.FittedCanary

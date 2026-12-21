import BanditRLProof.OnlineLeaderPotential
open Set Finset BanditRL.OnlineKTRate BanditRL.OnlineConvex BanditRL.OnlineBregman
noncomputable section
open BanditRL.OnlineLearning.Leader
namespace Tests.PotentialCanary

def penalties (i : ℕ) (z : ℝ) : ℝ := if i = 0 then 0 else (z-1)^2

/-- The last penalty changes at the comparator but its infimum stays at zero. -/
theorem moving_penalty :
    play univ penalties (fun _ z => (inner ℝ (0:ℝ) z : EReal)) (fun _ => 1) (1+1) ∧
    sInf (penalties 0 '' univ) = sInf (penalties 1 '' univ) ∧
    BddBelow (penalties 1 '' univ) := by
  have h (i : ℕ) : IsLeast (penalties i '' univ) 0 := by
    refine ⟨⟨1,mem_univ _,by simp [penalties]⟩,?_⟩
    rintro _ ⟨z,_,rfl⟩
    unfold penalties
    split
    · exact le_rfl
    · exact sq_nonneg _
  refine ⟨?_,(h 0).csInf_eq.trans (h 1).csInf_eq.symm,(h 1).bddBelow⟩
  intro i _
  refine ⟨mem_univ _,fun z _ => ?_⟩
  simpa [obj,penalties] using (h i).2 (show penalties i z ∈ penalties i '' univ from ⟨z,mem_univ _,rfl⟩)

/-- With zero losses the displayed gap formula can still report one. -/
theorem penalty_only :
    let g := fun _ : ℕ => (0:ℝ)
    let B := fun i θ => (generalGap (restrictedPenalty univ (penalties i)) 0 θ).toReal
    B 1 0 + (∑ i ∈ range 1, (B (i+1) (dualState g (i+1)) - B i (dualState g i) +
      inner ℝ (g i) 1)) - B 1 (dualState g 1) = 1 := by
  intro g B
  have h := gap_discrepancy univ penalties g (fun _ => 1) 1 0 moving_penalty.1
    (mem_univ _) moving_penalty.2.1 moving_penalty.2.2
  simpa [g,B,penalties] using h

/-- Evaluate the repaired right side for the same changing penalty. -/
theorem penalty_repaired :
    let g := fun _ : ℕ => (0:ℝ)
    let B := fun i θ => (generalGap (restrictedPenalty univ (penalties i)) 0 θ).toReal
    B 1 0 + (∑ i ∈ range 1, (B (i+1) (dualState g (i+1)) - B i (dualState g i) -
      (penalties (i+1) 0 - penalties i 0) + inner ℝ (g i) (1-0))) -
      B 1 (dualState g 1) = 0 := by
  intro g B
  have h := gap_repair univ penalties g (fun _ => 1) 1 0 moving_penalty.1
    (mem_univ _) moving_penalty.2.1 moving_penalty.2.2
  simpa [g,B] using h.symm

theorem quadratic_gap :
    generalGap (fun z : ℝ => ((z^2 : ℝ) : EReal)) 2 (gradient (fun z : ℝ => z^2) 1) =
      (divergence (fun z : ℝ => z^2) 2 1 : EReal) := by
  exact smooth_gap (fun z => z^2) 2 1 (Even.convexOn_pow (by decide : Even 2)) (by fun_prop)

end Tests.PotentialCanary

import BanditRLProof.OnlineLinearizedLeader
import Tests.OnlineVariableLeader
open Set Finset BanditRL.OnlineKTRate BanditRL.OnlineConvex BanditRL.OnlineSubgradientDescent
noncomputable section
open BanditRL.OnlineLearning.Leader
namespace Tests.LinLeaderCanary

open BanditRL.OnlineLearning Tests.RatesCanary

def line : Domain (E := ℝ) := ⟨univ,univ_nonempty,isClosed_univ,convex_univ⟩

/-- A real regularizer alone does not guarantee a first play. -/
theorem unattained (y : ℕ → ℝ) (k : ℕ → ℝ →L[ℝ] ℝ) :
    ¬ linearized line (fun _ z => z) ℓ y k 1 := by
  intro h
  have he := (h.1 0 (by decide)).2 (y 0 - 1) (mem_univ _)
  simp only [obj,range_zero,sum_empty,add_zero,EReal.coe_le_coe_iff] at he
  linarith

/-- The two linear losses in the rate example have exactly the supports fed back. -/
theorem affine_run : linearized line (scaledPenalty ψ (ψ 0) η 2) ℓ x g 2 := by
  refine ⟨two_decisions,?_⟩
  intro i _
  have he : ℓ i = fun z => ((inner ℝ (vec (g i)) z + 0 : ℝ) : EReal) := linear_eq g i
  rw [he]
  refine ⟨⟨affine_proper _ _,?_⟩,?_⟩
  · intro z _
    rw [affine_subdifferential]
    exact singleton_nonempty _
  · rw [affine_subdifferential]
    exact mem_singleton _

/-- Even with exact linearization the unsigned two-term estimate can fail. -/
theorem increasing_fails :
    let R := comparatorRegret (fun i z => (ℓ i z).toReal) x (-2) 2
    let B := (ψ (-2) - ψ 0) / η 1 + ∑ i ∈ range 2, η i / (2*2) * ‖g i‖^2
    let C := ∑ i ∈ range (2-1), (1 / η i - 1 / η (i+1)) * (ψ (x (i+1)) - ψ 0)
    B < R ∧ R ≤ B+C := by
  intro R B C
  exact ⟨correction_needed.2.2.2.1,(linear_cost line ψ 2 ℓ 2 η 0 x (-2) g laws.1
    (by decide) laws.2.2.2.1 (mem_univ _) laws.2.2.1 affine_run (mem_univ _)).1⟩

theorem first_short :
    comparatorRegret (fun i z => (ℓ i z).toReal) x (-1) 1 ≤
      (ψ (-1) - ψ 0) / η 0 + ∑ i ∈ range 1, η i / (2*2) * ‖g i‖^2 := by
  have h : linearized line (scaledPenalty ψ (ψ 0) η 1) ℓ x g 1 := by
    refine ⟨?_,fun i hi => affine_run.2 i (by omega)⟩
    intro i hi
    have he : i = 0 := by omega
    subst i
    exact affine_run.1 0 (by decide)
  exact (linear_cost line ψ 2 ℓ 1 η 0 x (-1) g laws.1 (by decide)
    (fun i hi => laws.2.2.2.1 i (by omega)) (mem_univ _) laws.2.2.1 h (mem_univ _)).2
      (fun i hi => by omega)

end Tests.LinLeaderCanary

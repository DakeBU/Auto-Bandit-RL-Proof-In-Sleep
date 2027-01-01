import BanditRLProof.OnlineCombine
open Finset BanditRL.OnlineLearning BanditRL.OnlineLinearization BanditRL.OnlineConvex
open BanditRL.OnlineCombine
noncomputable section
namespace Tests.CombineCanary

private theorem scalar (x y : ℝ) : inner ℝ x y = y * x := rfl

def constant (c : ℝ) : LinearPolicy (E := ℝ) := fun _ _ => c

def quad (_ : ℕ) (x : ℝ) := x^2

theorem shifted_quadratic :
    let A := constant 1
    let g := fun _ : ℕ => (6:ℝ)
    let x := linearRun (translated A 2) g
    comparatorRegret quad x 1 1 = 8 ∧
    comparatorRegret quad x 1 1 ≤ linearCost A g (1-2) 1 ∧
    linearCost A g (1-2) 1 = 12 ∧
    (2:ℝ) ∉ SourceSubdifferential (fun y => (quad 0 y : EReal)) (x 0) := by
  intro A g x
  have hg : ∀ t < 1, g t ∈ SourceSubdifferential
      (fun y => (quad t y : EReal)) (linearRun (translated A 2) g t) := by
    intro t _ y
    rw [← EReal.coe_add,EReal.coe_le_coe_iff]
    norm_num [g,A,translated,constant,linearRun,quad,scalar]
    nlinarith [sq_nonneg (y-3)]
  obtain ⟨hu,he⟩ := at_shift A g 1 quad 2 hg 1
  refine ⟨?_,hu.trans_eq he,?_,?_⟩
  · norm_num [comparatorRegret,x,linearRun,constant,translated,A,quad]
  · norm_num [linearCost,comparatorRegret,linearRun,constant,A,g,linearLoss,scalar]
  · intro bad
    have h := bad 1
    rw [← EReal.coe_add,EReal.coe_le_coe_iff] at h
    norm_num [x,A,quad,linearRun,translated,constant,scalar] at h

theorem sharp_fee :
    let A := constant 1
    let B := constant (-2)
    let g := fun _ : ℕ => (3:ℝ)
    linearCost (pair A B) g 4 1 = -15 ∧
    linearCost (pair A B) g 4 1 =
      3 + min (linearCost A g 4 1) (linearCost B g 4 1) := by
  intro A B g
  have ha : linearCost A g 0 1 ≤ 3 := by
    norm_num [linearCost,comparatorRegret,linearRun,constant,A,g,linearLoss,scalar]
  have hb : linearCost B g 0 1 ≤ 3 := by
    norm_num [linearCost,comparatorRegret,linearRun,constant,B,g,linearLoss,scalar]
  refine ⟨?_,le_antisymm ((pair_regret A B g 1).2 3 ha hb 4) ?_⟩ <;>
    norm_num [linearCost,comparatorRegret,linearRun,constant,A,B,g,linearLoss,scalar,pair]

example (A B : LinearPolicy (E := ℝ)) (g : ℕ → ℝ) (u : ℝ) :
    linearCost (pair A B) g u 0 = 0 := by simp [linearCost,comparatorRegret]

#print axioms shifted_quadratic
#print axioms sharp_fee
end Tests.CombineCanary

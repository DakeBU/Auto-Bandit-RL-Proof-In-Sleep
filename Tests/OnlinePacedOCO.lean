import BanditRLProof.OnlinePacedOCO
open Finset BanditRL.OnlineExperts BanditRL.OnlineKT BanditRL.OnlineLearning
open BanditRL.OnlineConvex
noncomputable section
namespace Tests.PaceScalarCanary

def grad (j : ℕ) : ℝ := if j % 2 = 0 then 1 else -1
def linear (j : ℕ) (x : ℝ) := grad j * x

theorem oscillation :
    let x := pacePlay 4 2 1 grad
    x 0 = 0 ∧ x 1 = -1/3 ∧ x 2 = 0 ∧ x 3 = -1/6 ∧
      (∀ u, comparatorRegret linear x u 4 = 1/2) ∧ comparatorRegret linear x 0 4 ≤ 2 := by
  intro x
  have h (j : ℕ) : x j = fraction 1 (fun i => -grad i) j *
      (2 * growth 1 (fun i => -grad i) j) := by
    unfold x pacePlay
    rw [pace_stake]
    norm_num
  have h0 : x 0 = 0 := by rw [h]; norm_num [fraction,ktPrefix]
  have h1 : x 1 = -1/3 := by
    rw [h]; norm_num [fraction,ktPrefix,growth,sum_range_succ,prod_range_succ,grad]
  have h2 : x 2 = 0 := by
    rw [h]; norm_num [fraction,ktPrefix,sum_range_succ,grad]
  have h3 : x 3 = -1/6 := by
    rw [h]; norm_num [fraction,ktPrefix,growth,sum_range_succ,prod_range_succ,grad]
  refine ⟨h0,h1,h2,h3,?_,?_⟩
  · intro u
    norm_num [comparatorRegret,linear,sum_range_succ,h0,h1,h2,h3,grad]
  · have support (j : ℕ) (_ : j < 4) :
        grad j ∈ SourceSubdifferential (fun y => (linear j y : EReal)) (x j) := by
      intro y
      rw [← EReal.coe_add,EReal.coe_le_coe_iff]
      change grad j * x j + (y-x j) * grad j ≤ grad j * y
      exact le_of_eq (by ring)
    have bound (j : ℕ) (_ : j < 4) : |grad j| ≤ 1 := by
      unfold grad
      split <;> norm_num
    have hr := play_regret 4 2 1 grad (by decide) (by norm_num) (by norm_num)
      linear support bound 0
    norm_num at hr
    exact hr

#print axioms oscillation
end Tests.PaceScalarCanary

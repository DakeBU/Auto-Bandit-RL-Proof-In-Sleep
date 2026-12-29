import BanditRLProof.RL.TreePolicyBudget
open MeasureTheory ProbabilityTheory BanditRLProof.LowerBounds BanditRLProof.FiniteHorizonRL
noncomputable section
open BanditRLProof.LinearTree
namespace Tests.TreePolicyBudgetCanary

theorem tie_default :
    firstMajority false (fun _ => 1/2) [true,false] = false := by
  norm_num [firstMajority]

theorem skip_small :
    firstMajority false (fun a => if a then 47/50 else 3/50) [false,true] = true := by
  norm_num [firstMajority]

theorem initial_accept {A Q Y X : Type*} [MeasurableSpace A] [MeasurableSpace Q]
    [MeasurableSpace Y] [MeasurableSpace X]
    (D : SearchRule A Q Y X) (S : A → Q → Y) (r : A → Q → ℝ) (k : A)
    (w : X → Bool) (hw : Measurable w) (x : X) (h : w x = true) :
    acceptance D S r k w hw 0 x = 1 := by
  simp [acceptance, recovery, report, h]

end Tests.TreePolicyBudgetCanary

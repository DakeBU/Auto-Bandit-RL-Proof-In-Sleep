import BanditRLProof.RL.ChainJoint
import Tests.ChainTable
import Tests.ChainObstruction
import Mathlib.Tactic

open Finset MeasureTheory ProbabilityTheory
open BanditRLProof.DiscountedRL
open scoped ContDiff
noncomputable section
namespace Tests.ChainJointCanary

open BanditRLProof.PolicyGradient Tests.ChainTableCanary Tests.ChainObstructionCanary

theorem joint_gap (P : Kernel (Fin 6 × Fin 4) (Fin 6)) [IsMarkovKernel P]
    (hP : ∀ t, P t = Measure.dirac (chainMove 4 t)) :
    ∃ (π : Kernel (Fin 6) (Fin 4)) (_ : IsMarkovKernel π),
      (∀ s (i : Fin 3), (π s).real {i.castSucc} = table 4 (s,i)) ∧
      205/648 ≤ topV P
        (chainPayoff 4 (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)) (chainDiscount 4)
        (chainIndex 4 0) - stateValue P π
        (chainPayoff 4 (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)) (chainDiscount 4)
        (chainIndex 4 0) := by
  obtain ⟨⟨π,hπ,hm⟩,_,_,hr⟩ :=
    chain_policy_obstruction 4 (by decide) P hP _ (feasible 4) (strict 4)
  exact ⟨π,hπ,hm,by rw [← (hr π hm).1]; exact positive_gap P hP⟩

theorem log_bound : Real.log (2*((4097:ℕ):ℝ)) ≤ 14 := by
  have he := Real.log_le_log (show 0 < 2*((4097:ℕ):ℝ) by norm_num)
    (show 2*((4097:ℕ):ℝ) ≤ (2:ℝ)^14 by norm_num)
  rw [Real.log_pow] at he
  norm_num at he ⊢
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

theorem six_fits : ((6:ℕ):ℝ) ≤ ((4097:ℕ):ℝ) / (40 * Real.log (2*((4097:ℕ):ℝ))) - 1 := by
  apply (chain_threshold_log_test 4097 (by decide) 6).mpr
  have he := log_bound
  norm_num at he ⊢
  linarith

theorem sixth_on_boundary :
    ‖iteratedFDeriv ℝ 6 (chainObjective 4097) (table 4097)‖ ≤ (1/3:ℝ)^(((4097:ℕ):ℝ)/4) :=
  chain_objective_decay 4097 (by decide) _ (feasible 4097) (strict 4097) 6 six_fits

theorem all_six (k : ℕ) (hk : k ≤ 6) :
    ‖iteratedFDeriv ℝ k (chainObjective 4097) (table 4097)‖ ≤ (1/3:ℝ)^(((4097:ℕ):ℝ)/4) :=
  chain_objective_decay 4097 (by decide) _ (feasible 4097) (strict 4097) k
    (le_trans (by exact_mod_cast hk) six_fits)

theorem value_small :
    |chainObjective 4097 (table 4097)| ≤ (1/3:ℝ)^(((4097:ℕ):ℝ)/4) := by
  have he := all_six 0 (by decide)
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at he
  exact he

end Tests.ChainJointCanary

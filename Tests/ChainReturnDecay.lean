import BanditRLProof.RL.ChainReturnDecay
import Tests.ChainOpenRows
import Tests.LocalDerivativeAgreement
import Tests.ChainTableAgreement
import Mathlib.Tactic

open Filter Topology Finset MeasureTheory ProbabilityTheory
open BanditRLProof.DiscountedRL
open scoped ContDiff
noncomputable section
namespace Tests.ChainReturnDecayCanary

open BanditRLProof.PolicyGradient Tests.ChainOpenRowsCanary Tests.LocalDerivativeAgreementCanary Tests.ChainTableAgreementCanary

theorem matches_model (H : ℕ) (h : 1 ≤ H)
    (P : Kernel (Fin (H+2) × Fin 4) (Fin (H+2))) [IsMarkovKernel P]
    (hP : ∀ t, P t = Measure.dirac (chainMove H t))
    (k : ℕ) (hk : (k:ℝ) ≤ (H:ℝ) / (40 * Real.log (2*(H:ℝ))) - 1) :
    ‖iteratedFDeriv ℝ k (chainObjective H) (b H)‖ ≤ (1/3:ℝ)^((H:ℝ)/4) := by
  apply chain_return_derivative_decay H h P hP _ (legal H)
    (fun s => by norm_num [b]) _ (chain_objective_local H h _ (legal H)) _ k hk
  exact Eventually.of_forall (fun y hy π _ hm => chain_table_return H h P hP y hy π hm)

theorem logarithm_window : Real.log (2*((4097:ℕ):ℝ)) ∈ Set.Ioo (9:ℝ) (91/10) := by
  have he : 2*((4097:ℕ):ℝ) = (2:ℝ)^(13:ℕ)*(4097/4096) := by norm_num
  rw [he, Real.log_mul (by positivity) (by positivity),Real.log_pow]
  have hl := Real.log_pos (show (1:ℝ) < 4097/4096 by norm_num)
  have hu := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4097/4096 by norm_num)
  constructor
  · change 9 < _
    norm_num
    linarith [Real.log_two_gt_d9]
  · change _ < 91/10
    norm_num
    linarith [Real.log_two_lt_d9]

theorem order_ten :
    ((10:ℕ):ℝ) ≤ ((4097:ℕ):ℝ) / (40 * Real.log (2*((4097:ℕ):ℝ))) - 1 := by
  apply (chain_threshold_log_test 4097 (by decide) 10).mpr
  have he := logarithm_window.2
  norm_num at he ⊢
  linarith

theorem order_eleven :
    ¬ ((11:ℕ):ℝ) ≤ ((4097:ℕ):ℝ) / (40 * Real.log (2*((4097:ℕ):ℝ))) - 1 := by
  rw [chain_threshold_log_test 4097 (by decide) 11]
  have he := logarithm_window.1
  norm_num at he ⊢
  linarith

theorem exact_order_range (k : ℕ) :
    ((k:ℝ) ≤ ((4097:ℕ):ℝ) / (40 * Real.log (2*((4097:ℕ):ℝ))) - 1) ↔ k ≤ 10 := by
  constructor
  · intro hk
    by_contra! hn
    exact order_eleven (le_trans (by exact_mod_cast (show 11 ≤ k by omega)) hk)
  · intro hk
    exact le_trans (by exact_mod_cast hk) order_ten

theorem realized_boundary_example :
    ∃ (P : Kernel (Fin (4097+2) × Fin 4) (Fin (4097+2))) (_ : IsMarkovKernel P)
      (π : Kernel (Fin (4097+2)) (Fin 4)) (_ : IsMarkovKernel π),
      (∀ t, P t = Measure.dirac (chainMove 4097 t)) ∧
      (∀ s (i : Fin 3), (π s).real {i.castSucc} = b 4097 (s,i)) ∧
      (∀ k ≤ 10, ‖iteratedFDeriv ℝ k (chainObjective 4097) (b 4097)‖ ≤
        (1/3:ℝ)^(((4097:ℕ):ℝ)/4)) ∧
      chainObjective 4097 (b 4097) = stateValue P π
          (chainPayoff 4097 (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0))
          (chainDiscount 4097) (chainIndex 4097 0) ∧
      (((4097:ℕ):ℝ)+1)/8 - (((4097:ℕ):ℝ)+1)^2 / 3^(4097:ℕ) ≤
        topV P (chainPayoff 4097 (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0))
          (chainDiscount 4097) (chainIndex 4097 0) -
        stateValue P π (chainPayoff 4097 (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0))
          (chainDiscount 4097) (chainIndex 4097 0) := by
  obtain ⟨P,hP,hm⟩ := chain_kernel_realized 4097
  obtain ⟨⟨π,hπ,ha⟩,_,hd,hv⟩ :=
    chain_policy_obstruction 4097 (by decide) P hm _ (legal 4097)
      (fun s => by norm_num [b])
  exact ⟨P,hP,π,hπ,hm,ha,fun k hk => hd k ((exact_order_range k).mpr hk),hv π ha⟩

end Tests.ChainReturnDecayCanary

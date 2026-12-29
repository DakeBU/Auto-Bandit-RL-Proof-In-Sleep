import BanditRLProof.RL.ChainValueClause
import Tests.ChainCandidate
import Tests.ChainBenchmark
import Mathlib.Tactic

open Finset MeasureTheory ProbabilityTheory
open BanditRLProof.DiscountedRL
noncomputable section
namespace Tests.ChainValueClauseCanary

open BanditRLProof.PolicyGradient Tests.ChainCandidateCanary Tests.ChainBenchmarkCanary

def lastZero (_ : Fin 6) : Fin 3 → ℝ := ![1/8,3/8,1/2]

theorem last_zero_box (s : Fin 6) (i : Fin 3) :
    lastZero s i ∈ Set.Ioo (0:ℝ) 1 := by
  fin_cases i <;> norm_num [lastZero]

theorem all_mass (s : Fin 6) :
    ∑ i, lastZero s i = 1 := by
  norm_num [lastZero,Fin.sum_univ_succ]

theorem allowed_residual_zero :
    ∃ π : Kernel (Fin 6) (Fin 4), IsMarkovKernel π ∧
      ∀ s (i : Fin 3), (π s).real {i.castSucc} = lastZero s i :=
  chain_direct_exists 4 lastZero last_zero_box (fun s => (all_mass s).le)

theorem matched_unit (P : Kernel (Fin 6 × Fin 4) (Fin 6)) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove 4 x))
    (π : Kernel (Fin 6) (Fin 4)) [IsMarkovKernel π]
    (hm : ∀ s (i : Fin 3), (π s).real {i.castSucc} = lastZero s i) :
    205/648 ≤ topV P (chainPayoff 4 (fun _ => 1)) (chainDiscount 4) (chainIndex 4 0) -
      stateValue P π (chainPayoff 4 (fun _ => 1)) (chainDiscount 4) (chainIndex 4 0) := by
  have he := chain_direct_gap 4 (by decide) P hP (fun _ => 1) (by simp) rfl
    lastZero (by intro s; norm_num [lastZero]) π hm
  norm_num at he ⊢
  exact he

theorem genuine_caption_gap (P : Kernel (Fin 6 × Fin 4) (Fin 6)) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove 4 x)) :
    ∃ (π : Kernel (Fin 6) (Fin 4)) (_ : IsMarkovKernel π),
      (∀ s (i : Fin 3), (π s).real {i.castSucc} = lastZero s i) ∧
      205/648 ≤ topV P (chainPayoff 4 (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)) (chainDiscount 4) (chainIndex 4 0) -
        stateValue P π (chainPayoff 4 (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)) (chainDiscount 4) (chainIndex 4 0) := by
  obtain ⟨⟨π,hπ,hm⟩,h⟩ := chain_value_clause 4 (by decide) P hP lastZero
    last_zero_box (fun s => (all_mass s).le) (by intro s; norm_num [lastZero])
  refine ⟨π,hπ,hm,?_⟩
  have he := h π hm
  norm_num at he ⊢
  exact he

theorem fully_positive_row :
    ∃ π : Kernel (Fin 6) (Fin 4), IsMarkovKernel π ∧
      ∀ s (i : Fin 3), (π s).real {i.castSucc} = 1/8 := by
  exact chain_direct_exists 4 (fun _ _ => 1/8) (fun _ _ => by norm_num)
    (fun _ => by norm_num)

end Tests.ChainValueClauseCanary

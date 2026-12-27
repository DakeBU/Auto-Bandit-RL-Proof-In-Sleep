import BanditRLProof.RL.ChainTable
import Mathlib.Tactic

open Finset MeasureTheory ProbabilityTheory
open BanditRLProof.DiscountedRL
open scoped ContDiff
noncomputable section
namespace Tests.ChainTableCanary

open BanditRLProof.PolicyGradient

def table (H : ℕ) : EuclideanSpace ℝ (Fin (H+2) × Fin 3) :=
  WithLp.toLp 2 (fun u => ![1/8,3/8,1/2] u.2)

theorem positive (H : ℕ) (s : Fin (H+2)) (i : Fin 3) :
    table H (s,i) ∈ Set.Ioo (0:ℝ) 1 := by
  fin_cases i <;> norm_num [table]

theorem row_sum (H : ℕ) (s : Fin (H+2)) : ∑ i, table H (s,i) = 1 := by
  norm_num [Fin.sum_univ_succ,table]

theorem feasible (H : ℕ) : table H ∈ chainTableSet H :=
  ⟨positive H,fun s => (row_sum H s).le⟩

theorem strict (H : ℕ) (s : Fin (H+2)) : table H (s,0) < 1/4 := by
  norm_num [table]

theorem inside (H : ℕ) : table H ∈ chainStrip H :=
  chain_table_strip H (feasible H)

theorem border_markov (H : ℕ) :
    ∃ π : Kernel (Fin (H+2)) (Fin 4), IsMarkovKernel π ∧
      ∀ s (i : Fin 3), (π s).real {i.castSucc} = table H (s,i) :=
  chain_table_realized H _ (feasible H)

theorem bad_sum : WithLp.toLp 2
    (fun _ : Fin (4+2) × Fin 3 => (1/2:ℝ)) ∉ chainTableSet 4 := by
  intro hx
  have he := hx.2 0
  norm_num at he

end Tests.ChainTableCanary

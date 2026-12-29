import BanditRLProof.RL.ChainStrip
import Mathlib.Tactic

open Finset MeasureTheory ProbabilityTheory
open BanditRLProof.DiscountedRL
open scoped ContDiff
noncomputable section
namespace Tests.ChainStripCanary

open BanditRLProof.PolicyGradient

def table (r : ℝ) : EuclideanSpace ℝ (Fin (1+2) × Fin 3) :=
  WithLp.toLp 2 (fun _ => r)

theorem right_entry (r : ℝ) (i : ℕ) : chainRight 1 (table r) i = r := rfl

theorem strip_table (r : ℝ) : table r ∈ chainStrip 1 ↔ 0 < r ∧ r < 1 := by
  constructor
  · exact fun hx => hx 0 (by decide)
  · exact fun hr _ _ => hr

theorem valid_quarter : table (1/4) ∈ chainStrip 1 :=
  (strip_table _).mpr (by norm_num)

theorem zero_fails : table 0 ∉ chainStrip 1 := by
  norm_num [strip_table]

theorem one_fails : table 1 ∉ chainStrip 1 := by
  norm_num [strip_table]

theorem outside_simplex : table (1/2) ∈ chainStrip 1 ∧
    (1:ℝ) < ∑ i : Fin 3, table (1/2) (0,i) := by
  constructor
  · exact (strip_table _).mpr (by norm_num)
  · norm_num [table,Fin.sum_univ_succ]

end Tests.ChainStripCanary

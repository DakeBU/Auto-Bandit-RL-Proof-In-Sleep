import BanditRLProof.RL.TableVector
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.TableVectorCanary

open BanditRLProof.PolicyGradient

def row34 (_ : Unit) (a : Bool) : ℝ := if a then 4 else 3

theorem vector_345 : ‖tableVector row34‖ = 5 := by
  rw [table_vector_norm]
  norm_num [tableMagnitude, row34, Fintype.sum_bool]

theorem beyond_largest : 4 < ‖tableVector row34‖ := by
  rw [vector_345]
  norm_num

theorem empty_rows (θ : Empty → Bool → ℝ) : ‖tableVector θ‖ = 0 := by
  rw [table_vector_norm]
  simp [tableMagnitude]

theorem move_one (t : ℝ) :
    tableVector (row34 + t • logitUnit () true) ((), true) = 4+t := by
  rw [vector_coordinate_line]
  simp [row34, tableVector]

theorem other_entry (t : ℝ) :
    tableVector (row34 + t • logitUnit () true) ((), false) = 3 := by
  rw [vector_coordinate_line]
  simp [row34, tableVector]

theorem read_at_start :
    tableObjective (fun θ => θ () true - θ () false) (tableVector row34) = 1 := by
  norm_num [tableObjective, tableVector, row34]

end Tests.TableVectorCanary

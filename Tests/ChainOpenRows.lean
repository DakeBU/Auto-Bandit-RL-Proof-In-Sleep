import BanditRLProof.RL.ChainOpenRows
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

open Filter Topology Finset MeasureTheory ProbabilityTheory
open BanditRLProof.DiscountedRL
open scoped ContDiff
noncomputable section
namespace Tests.ChainOpenRowsCanary

open BanditRLProof.PolicyGradient

def b (H : ℕ) : EuclideanSpace ℝ (Fin (H+2) × Fin 3) :=
  WithLp.toLp 2 (fun u => ![1/8,3/8,1/2] u.2)

theorem row (H : ℕ) (s : Fin (H+2)) : ∑ i, b H (s,i) = 1 := by
  norm_num [b,Fin.sum_univ_succ]

theorem legal (H : ℕ) : b H ∈ chainTableSet H := by
  refine ⟨?_, fun s => (row H s).le⟩
  intro s i
  fin_cases i <;> norm_num [b]

theorem boundary (H : ℕ) : b H ∉ chainOpenRows H := by
  intro h
  have he := h.2 0
  rw [row] at he
  exact (lt_irrefl _) he

theorem approach (H : ℕ) : b H ∈ closure (chainOpenRows H) :=
  chain_rows_closure H _ (legal H)

theorem halved (H : ℕ) : (1/2:ℝ) • b H ∈ chainOpenRows H :=
  chain_shrink_rows H _ (legal H) _ (by norm_num)

theorem halved_legal (H : ℕ) : (1/2:ℝ) • b H ∈ chainTableSet H :=
  chain_open_rows_subset H (halved H)

theorem cannot_scale_zero (H : ℕ) : (0:ℝ) • b H ∉ chainTableSet H := by
  intro he
  have hi := (he.1 0 0).1
  simp at hi

end Tests.ChainOpenRowsCanary

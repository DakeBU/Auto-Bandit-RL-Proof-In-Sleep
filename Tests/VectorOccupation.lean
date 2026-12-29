import BanditRLProof.RL.VectorOccupation
import Tests.InitialOccupation
import Tests.PolicyFactor
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace Tests.VectorOccupationCanary

open BanditRLProof.PolicyGradient Tests.InitialOccupationCanary Tests.PolicyFactorCanary

def weights (x : Bool × Bool) : ℝ × ℝ := if x.2 then (1,-2) else (-1,2)

theorem signed_path (ω : ℕ → Bool × Bool) :
    Summable (fun t => ((1:ℝ)/2)^t • weights (ω t)) :=
  (path_vector_basis (1/2) (by norm_num) (by norm_num) weights ω).summable

theorem signed_table :
    let ν := paths (transition restart flip) (choose flip ∘ₘ coin)
    (∫ ω, ∑' t : ℕ, ((1:ℝ)/2)^t • weights (ω t) ∂ν) =
      (2:ℝ) • ∑ x, planMass restart (1/2) coin flip x • weights x := by
  simpa only [show (1 - (1:ℝ)/2)⁻¹ = 2 by norm_num] using vector_occupation restart flip coin (1/2) (by norm_num) (by norm_num) weights

theorem zero_origin (ω : ℕ → Bool × Bool) :
    (∑ x, pathReturn (({x} : Set (Bool × Bool)).indicator 1) 0 ω • weights x) =
      weights (ω 0) := by
  rw [← (path_vector_basis 0 le_rfl zero_lt_one weights ω).tsum_eq]
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [zero_pow hn]

theorem paired_zero :
    let ν := paths (transition restart flip) (choose flip ∘ₘ coin)
    (∫ ω, ∑' t : ℕ, (0:ℝ)^t • weights (ω t) ∂ν) = 0 := by
  intro ν
  rw [vector_occupation restart flip coin 0 le_rfl zero_lt_one weights]
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, first_pair, weights, Prod.smul_mk,
    Prod.mk_add_mk, Prod.mk_zero_zero]

end Tests.VectorOccupationCanary

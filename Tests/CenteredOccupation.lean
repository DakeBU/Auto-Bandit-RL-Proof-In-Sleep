import BanditRLProof.RL.CenteredOccupation
import Tests.InitialOccupation
import Tests.PolicyFactor
import Tests.VectorOccupation
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace Tests.CenteredOccupationCanary

open BanditRLProof.PolicyGradient Tests.InitialOccupationCanary Tests.PolicyFactorCanary Tests.VectorOccupationCanary

theorem fair_center (s : Bool) : ∑ a, (flip s).real {a} • weights (s,a) = 0 := by
  norm_num [Tests.InitialOccupationCanary.flip, Fintype.sum_bool, coin_mass, weights, Prod.smul_mk, Prod.mk_add_mk,
    Prod.mk_zero_zero]

theorem change_value :
    let d := planMass restart (1/2) coin flip
    (∑ x, d x • (actionValue restart flip bit (1/2) x • weights x)) =
      ∑ x, d x • (advantage restart bit (1/2) flip x • weights x) :=
  advantage_shift restart flip coin (1/2) (by norm_num) (by norm_num) bit weights fair_center

theorem sampled_advantage :
    let ν := paths (transition restart flip) (choose flip ∘ₘ coin)
    (∫ ω, ∑' t : ℕ, ((1:ℝ)/2)^t • (futurePay bit (1/2) t ω • weights (ω t)) ∂ν) =
      (2:ℝ) • ∑ x, planMass restart (1/2) coin flip x •
        (advantage restart bit (1/2) flip x • weights x) := by
  obtain ⟨u,_,v⟩ := centered_means restart flip coin (1/2) (by norm_num) (by norm_num)
    bit bit_range weights fair_center
  simpa only [show (1 - (1:ℝ)/2)⁻¹ = 2 by norm_num] using u.trans v

theorem fails_without_centering :
    (∑ a, coin.real {a} * (bit (false,a) * 1)) = 1/2 ∧
      (∑ a, coin.real {a} * ((bit (false,a) - 1/2) * 1)) = 0 := by
  norm_num [Fintype.sum_bool, coin_mass, bit]

end Tests.CenteredOccupationCanary

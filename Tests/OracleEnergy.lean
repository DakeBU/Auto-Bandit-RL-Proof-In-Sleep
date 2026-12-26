import BanditRLProof.RL.OracleEnergy
import Tests.NoiseSquare
import Tests.ConditionalAlignment
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

noncomputable section
namespace Tests.OracleEnergyCanary

open BanditRLProof.PolicyGradient Tests.NoiseSquareCanary Tests.ConditionalAlignmentCanary

open BanditRLProof.DiscountedRL

theorem from_cap : MemLp draw13 2 fairBit :=
  oracle_square fairBit ⊥ bot_le knownTwo draw13 stronglyMeasurable_const known_square
    draw_meas 1 cap_one

theorem conditional_five :
    fairBit[fun b => ‖draw13 b‖^2 | ⊥] ≤ᵐ[fairBit] fun _ => (5:ℝ) := by
  have h := (conditional_oracle fairBit ⊥ bot_le knownTwo draw13 stronglyMeasurable_const
    known_square draw_meas 1 cap_one unbiased_draw).2.2
  have hc (b : Bool) : ‖knownTwo b‖^2 + 1^2 = 5 := by norm_num [knownTwo]
  simpa only [hc] using h

theorem integrated_five : (∫ b, ‖draw13 b‖^2 ∂fairBit) ≤ 5 := by
  have h := oracle_energy fairBit ⊥ bot_le knownTwo draw13 stronglyMeasurable_const
    known_square draw_meas 1 cap_one unbiased_draw
  have hc : (∫ b, ‖knownTwo b‖^2 ∂fairBit) + 1^2 = 5 := by
    simp only [knownTwo, integral_const, probReal_univ, one_smul]
    norm_num
  exact h.trans_eq hc

theorem biased_cap : noiseBound fairBit ⊥ (fun _ => (1:ℝ)) 1 := by
  unfold noiseBound
  simp only [norm_one, condLExp_const bot_le]
  exact EventuallyLE.rfl

theorem biased_raw_failure :
    ¬ (∫ _b, ‖(3:ℝ)‖^2 ∂fairBit) ≤ (∫ _b, ‖(2:ℝ)‖^2 ∂fairBit) + 1^2 := by
  simp only [integral_const,probReal_univ,one_smul]
  norm_num

theorem revealed_alignment :
    fairBit[fun b => inner ℝ (draw13 b) (draw13 b) | inferInstance] =ᵐ[fairBit]
      fun b => ‖draw13 b‖^2 := by
  have h : StronglyMeasurable draw13 := (measurable_of_finite _).stronglyMeasurable
  apply conditional_alignment fairBit _ le_rfl _ _ h draw_square draw_square
  exact (condExp_of_stronglyMeasurable le_rfl h Integrable.of_finite).eventuallyEq

end Tests.OracleEnergyCanary

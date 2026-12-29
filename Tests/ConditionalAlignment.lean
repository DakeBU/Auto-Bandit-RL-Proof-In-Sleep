import BanditRLProof.RL.ConditionalAlignment
import Tests.NoiseSquare
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

noncomputable section
namespace Tests.ConditionalAlignmentCanary

open BanditRLProof.PolicyGradient Tests.NoiseSquareCanary

open BanditRLProof.DiscountedRL

theorem unbiased_draw : fairBit[draw13 | ⊥] =ᵐ[fairBit] knownTwo := by
  have h : (∫ b, draw13 b ∂fairBit) = 2 := by
    rw [integral_fintype Integrable.of_finite]
    norm_num [fair_mass,draw13,Fintype.sum_bool]
  rw [condExp_bot,h]
  exact EventuallyEq.rfl

theorem genuine_noise : ¬ AEStronglyMeasurable[⊥] draw13 fairBit := by
  intro h
  have he := (condExp_of_aestronglyMeasurable' bot_le h Integrable.of_finite).symm.trans unbiased_draw
  have h0 : (fun b => ‖draw13 b - knownTwo b‖^2) =ᵐ[fairBit] fun _ => (0:ℝ) := by
    filter_upwards [he] with b hb
    simp [hb]
  have hx := exact_error
  rw [integral_congr_ae h0] at hx
  norm_num at hx

theorem known_square : MemLp knownTwo 2 fairBit := memLp_const _

theorem draw_square : MemLp draw13 2 fairBit :=
  (memLp_two_iff_integrable_sq_norm draw_meas).mpr Integrable.of_finite

theorem aligned_four :
    fairBit[fun b => inner ℝ (knownTwo b) (draw13 b) | ⊥] =ᵐ[fairBit] fun _ => (4:ℝ) := by
  have h := conditional_alignment fairBit ⊥ bot_le knownTwo draw13
    stronglyMeasurable_const known_square draw_square unbiased_draw
  have hc (b : Bool) : ‖knownTwo b‖^2 = 4 := by norm_num [knownTwo]
  simpa only [hc] using h

theorem raw_five : (∫ b, ‖draw13 b‖^2 ∂fairBit) = 5 := by
  rw [mean_square_split fairBit ⊥ bot_le knownTwo draw13 stronglyMeasurable_const
    known_square draw_square unbiased_draw, exact_error]
  simp only [knownTwo, integral_const, probReal_univ, one_smul]
  norm_num

end Tests.ConditionalAlignmentCanary

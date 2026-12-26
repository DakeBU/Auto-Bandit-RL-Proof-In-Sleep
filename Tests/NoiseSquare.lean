import BanditRLProof.RL.NoiseSquare
import BanditRLProof.RL.EmpiricalDeviation
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

noncomputable section
namespace Tests.NoiseSquareCanary

open BanditRLProof.PolicyGradient

open BanditRLProof.DiscountedRL

def draw13 (b : Bool) : ℝ := if b then 3 else 1

def knownTwo (_ : Bool) : ℝ := 2

theorem draw_meas : AEStronglyMeasurable draw13 fairBit :=
  (measurable_of_finite _).aestronglyMeasurable

theorem unit_error (b : Bool) : ‖draw13 b - knownTwo b‖^2 = 1 := by
  cases b <;> norm_num [knownTwo,draw13,Real.norm_eq_abs]

theorem cap_one : noiseBound fairBit ⊥ (fun b => draw13 b - knownTwo b) 1 := by
  unfold noiseBound
  simp only [unit_error,one_pow,condLExp_const bot_le]
  exact EventuallyLE.rfl

theorem negative_scale : noiseBound fairBit ⊥ (fun b => draw13 b - knownTwo b) (-1) := by
  simpa [noiseBound] using cap_one

theorem cap_zero : noiseBound fairBit ⊥ (fun _ => (0:ℝ)) 0 := by
  unfold noiseBound
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    condLExp_const bot_le]
  exact EventuallyLE.rfl

theorem finite_error : MemLp (fun b => draw13 b - knownTwo b) 2 fairBit :=
  (noise_square fairBit ⊥ bot_le _ (draw_meas.sub aestronglyMeasurable_const) 1 cap_one).1

theorem exact_error :
    (∫ b, ‖draw13 b - knownTwo b‖^2 ∂fairBit) = 1 := by
  simp only [unit_error, integral_const, probReal_univ, one_smul]

theorem energy_lower_limit {a : ℝ}
    (ha : noiseBound fairBit ⊥ (fun b => draw13 b - knownTwo b) a) : 1 ≤ a^2 := by
  rw [← exact_error]
  exact noise_energy fairBit ⊥ bot_le _ (draw_meas.sub aestronglyMeasurable_const) a ha

end Tests.NoiseSquareCanary

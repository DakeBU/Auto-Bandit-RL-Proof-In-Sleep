import BanditRLProof.RL.StateCollision

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open BanditRLProof.DiscountedRL
open BanditRLProof.RL.UniformLoss

namespace Tests.StateCollisionCanary

theorem empty_sample (n : ℕ) [NeZero n] :
    Measure.pi (fun _ : Fin 0 => uniformPairs n)
      {D | ¬ Function.Injective (fun i => (D i).1)} = 0 := by
  apply nonpos_iff_eq_zero.mp
  simpa using state_collision n 0

theorem pair_of_draws :
    Measure.pi (fun _ : Fin 2 => uniformPairs 16)
      {D | ¬ Function.Injective (fun i => (D i).1)} ≤ (1:ℝ≥0∞)/4 := by
  apply (state_collision 16 2).trans
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_div]

end Tests.StateCollisionCanary

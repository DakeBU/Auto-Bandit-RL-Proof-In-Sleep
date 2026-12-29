import BanditRLProof.RL.ScoreEnergy

open Matrix BanditRLProof.OFUL
open BanditRLProof.RL.UniformNoise

namespace Tests.ScoreEnergyCanary

theorem empty_prefix {Ω : Type*} {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (hv : V.PosDef) (x : ℕ → Ω → Fin d → ℝ) (u : ℕ → Ω → ℝ) (w : Ω) :
    (matrixNorm (V + finiteHorizonFeatureGram x 0 w)⁻¹ (finiteHorizonNoiseScore x u 0 w))^2 ≤ 0 := by
  simpa using (score_energy V hv x u 0 w).1

theorem zero_error {Ω : Type*} {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (hv : V.PosDef) (x : ℕ → Ω → Fin d → ℝ) (n : ℕ) (w : Ω) :
    matrixNorm (V + finiteHorizonFeatureGram x n w)⁻¹
      (finiteHorizonNoiseScore x (fun _ _ => 0) n w) ≤ 0 := by
  have h := (score_energy V hv x (fun _ _ => 0) n w).2 0 le_rfl (by simp)
  simpa only [mul_zero,zero_mul] using h

end Tests.ScoreEnergyCanary

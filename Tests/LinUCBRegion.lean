import BanditRLProof.RL.LinUCBRegion

open MeasureTheory Matrix BanditRLProof.OFUL BanditRLProof.RL.LinUCB

namespace Tests.LinUCBRegionCanary

theorem zero_radius {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (hp : V.PosDef)
    (m x : Fin d → ℝ) :
    IsGreatest ((fun u => u ⬝ᵥ x) '' region V m 0) (m ⬝ᵥ x) := by
  simpa [optimisticScore,linearValue] using attain V hp m x 0 le_rfl

theorem zero_direction {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (hp : V.PosDef)
    (m : Fin d → ℝ) :
    IsGreatest ((fun u => u ⬝ᵥ (0 : Fin d → ℝ)) '' region V m 1) 0 := by
  simpa only [optimisticScore,linearValue,confidenceWidth, dotProduct_zero, zero_dotProduct,
    Real.sqrt_zero,mul_zero,add_zero] using attain V hp m 0 1 zero_le_one

theorem at_center {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (hp : V.PosDef)
    (m x : Fin d → ℝ) (b : ℝ) (hb : 0 ≤ b) :
    |(m-m) ⬝ᵥ x| ≤ Real.sqrt b * confidenceWidth V x :=
  band V hp m m x b (by simpa [region] using hb)

end Tests.LinUCBRegionCanary

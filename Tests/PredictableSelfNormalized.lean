import BanditRLProof.RL.PredictableSelfNormalized
import BanditRLProof.RL.AdaptedDesign
import BanditRLProof.ConcentrationConditionalMGF

open MeasureTheory ProbabilityTheory Matrix BanditRLProof.OFUL
open scoped NNReal ENNReal
open BanditRLProof.RL.SelfNormalized BanditRLProof.RL.AdaptedDesign BanditRLProof.DiscountedRL

namespace Tests.PredictableSelfNormalizedCanary

def lagged : ℕ → Bool × Bool → Fin 1 → ℝ
  | 0, _, _ => 1
  | i+1, w, _ => (i+2 : ℝ) + draw i w

theorem delayed_values (w : Bool × Bool) (k : ℕ) :
    lagged 1 w 0 = 2 + draw 0 w ∧ lagged (k+3) w 0 = k+4 := by
  constructor
  · simp [lagged]
  · simp [lagged,draw]
    ring

theorem delayed_event :
    let μ := fairBit.prod fairBit
    ENNReal.ofReal (1 - 1/10) ≤ μ {w | ∀ n : ℕ,
      let A := 1 + finiteHorizonFeatureGram lagged n w
      let z := WithLp.ofLp (finiteHorizonNoiseScore lagged draw n w)
      let q := z ⬝ᵥ (A⁻¹ *ᵥ z)
      let b := 2 * Real.log (Real.sqrt A.det / (1/10))
      q ≤ b ∧ Real.sqrt q ≤ Real.sqrt b} := by
  intro μ
  obtain ⟨hμ,F,_,_,_,_,law⟩ := timing
  have hx : ∀ i j, StronglyMeasurable[F i] (fun w => lagged i w j) := by
    rintro (_|i) j
    · exact stronglyMeasurable_const
    · exact stronglyMeasurable_const.add (law i).2.1.stronglyMeasurable
  have he : StronglyAdapted F (fun t w => match t with
      | 0 => (0:ℝ)
      | i+1 => draw i w) := by
    rintro (_|i)
    · exact stronglyMeasurable_const
    · exact (law i).2.1.stronglyMeasurable
  have hc : ∀ i, HasCondSubgaussianMGF (F i) (F.le i) (draw i)
      (constantSquaredVarianceProxy 1 i) μ := by
    intro i
    have hi : ∀ s : ℝ, Integrable (fun w => Real.exp (s * draw i w)) μ :=
      fun _ => Integrable.of_finite
    apply ProbabilityTheory.Kernel.HasSubgaussianMGF.of_rat
    · intro s
      simpa only [condExpKernel_comp_trim] using hi s
    · intro t
      have bound := BanditRLProof.Concentration.hasCondMGFUpperBoundAt_of_condExp_le
        _ (F.le i) (draw i) t ((t:ℝ)^2 / 2) hi ((law i).2.2.2 t)
      have hc1 : (constantSquaredVarianceProxy 1 i : ℝ) = 1 := by
        change (1:ℝ)^2 = 1
        norm_num
      simpa only [hc1,one_mul] using
        BanditRLProof.Concentration.Kernel.HasMGFUpperBoundAt.mgf_le bound
  have mass := BanditRLProof.RL.SelfNormalized.uniform μ 1 F lagged draw 1 (1/10) (by decide)
    Matrix.PosDef.one one_pos (by norm_num) (by norm_num) hx he hc
  simpa using mass

end Tests.PredictableSelfNormalizedCanary

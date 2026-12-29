import BanditRLProof.RL.LinUCBConfidence
import BanditRLProof.RL.AdaptedDesign
import BanditRLProof.ConcentrationConditionalMGF

open MeasureTheory ProbabilityTheory Matrix BanditRLProof.OFUL
open scoped NNReal ENNReal
open BanditRLProof.RL.LinUCB BanditRLProof.RL.AdaptedDesign BanditRLProof.DiscountedRL

namespace Tests.LinUCBConfidenceCanary

def previous : ℕ → Bool × Bool → Fin 1 → ℝ
  | 0, _, _ => 1
  | i+1, w, _ => draw i w

def response (i : ℕ) (w : Bool × Bool) : ℝ :=
  previous i w 0 + draw i w

theorem opposite_signs :
    response 0 (true,false) = 2 ∧ response 1 (true,false) = 0 ∧
    previous 2 (true,false) 0 = -1 := by
  norm_num [response,previous,draw]

theorem fair_path :
    let μ := fairBit.prod fairBit
    let E := {w | ∀ n : ℕ, covered 1 (radiusSq 1 1 1 1 (1/10)) (fun i => previous i w)
      (fun i => response i w) 1 n}
    MeasurableSet E ∧ ENNReal.ofReal (1-1/10) ≤ μ E := by
  intro μ E
  obtain ⟨hμ,F,_,_,_,_,law⟩ := timing
  have hx : ∀ i j, StronglyMeasurable[F i] (fun w => previous i w j) := by
    rintro (_|i) j
    · exact stronglyMeasurable_const
    · exact (law i).2.1.stronglyMeasurable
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
  have ha : ∀ᵐ w ∂μ, ∀ i, previous i w ⬝ᵥ previous i w ≤ (1:ℝ)^2 ∧
      response i w = 1 ⬝ᵥ previous i w + draw i w := by
    apply Filter.Eventually.of_forall
    intro w i
    refine ⟨?_,by simp [response,dotProduct]⟩
    rcases i with _ | _ | _ | i
    · norm_num [previous,dotProduct]
    · cases h : w.1 <;> norm_num [previous,draw,dotProduct,h]
    · cases h : w.2 <;> norm_num [previous,draw,dotProduct,h]
    · change (0 : Fin 1 → ℝ) ⬝ᵥ 0 ≤ (1:ℝ)^2
      norm_num
  have mass := all_coverage μ F 1 1 1 (1/10) 1 previous response draw (by decide)
    one_pos one_pos (by norm_num) (by norm_num) (by norm_num [euclideanLength,dotProduct])
    hx he hc (fun i => measurable_of_finite _) ha
  simpa only [one_pow,div_one] using mass

end Tests.LinUCBConfidenceCanary

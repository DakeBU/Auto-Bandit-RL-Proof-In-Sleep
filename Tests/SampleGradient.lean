import BanditRLProof.RL.SampleGradient
import Tests.GradientScore
import Tests.GradientOccupation
import Tests.GradientPath
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace Tests.SampleGradientCanary

open BanditRLProof.PolicyGradient Tests.GradientScoreCanary Tests.GradientOccupationCanary Tests.GradientPathCanary

def sampleVector {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] (v : Θ) (γ : ℝ) : Θ :=
  ∫ ω, ∑' t : ℕ, γ^t • (futurePay firstPrize γ t ω •
    scoreVector (actor v) 0 (ω t)) ∂actorLaw v

theorem sampled_vector {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] (v : Θ)
    (γ : ℝ) (hg : 0 ≤ γ) (hl : γ < 1) :
    sampleVector v γ = (1-γ)⁻¹ • ((1:ℝ)/2) • v := by
  have h := (lemma_9_5 sourceUnit (Measure.dirac ()) γ hg hl firstPrize valid_prize
    (actor v) 0 (smooth_actor v 0)).2
  exact h.trans (response_vector v γ hg hl).gradient

theorem half_discount {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] (v : Θ) :
    sampleVector v (1/2) = v := by
  rw [sampled_vector v _ (by norm_num) (by norm_num), smul_smul]
  norm_num

theorem two_coordinates :
    sampleVector (!₂[(3:ℝ),-1] : EuclideanSpace ℝ (Fin 2)) (1/2) = !₂[3,-1] :=
  half_discount _

theorem directional_readout :
    inner ℝ (sampleVector (!₂[(3:ℝ),-1] : EuclideanSpace ℝ (Fin 2)) (1/2))
      (!₂[1,2]) = 1 := by
  rw [half_discount]
  norm_num [PiLp.inner_apply, Fin.sum_univ_two]
  change (1:ℝ)*3 + -(2*1) = 1
  norm_num

theorem partial_sample_limit {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] (v : Θ) :
    Tendsto (fun T : ℕ => ∫ ω, ∑ t ∈ range T, ((1:ℝ)/2)^t •
      (futurePay firstPrize (1/2) t ω • scoreVector (actor v) 0 (ω t)) ∂actorLaw v)
      atTop (𝓝 v) := by
  have h := gradient_outer_limit sourceUnit (Measure.dirac ()) (1/2)
    (by norm_num) (by norm_num) firstPrize valid_prize (actor v) 0 (smooth_actor v 0)
  have he := (response_vector v (1/2) (by norm_num) (by norm_num)).gradient
  change Tendsto _ atTop (𝓝 (gradient (actorTotal v (1/2)) 0)) at h
  rw [he, smul_smul] at h
  norm_num at h
  exact h

end Tests.SampleGradientCanary

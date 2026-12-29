import BanditRLProof.RL.EpisodeIntegrability
import Tests.EpisodePrefix
import Tests.EpisodeRemainder
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace Tests.EpisodeIntegrabilityCanary

open BanditRLProof.PolicyGradient Tests.EpisodePrefixCanary Tests.EpisodeRemainderCanary

theorem measured_pair (T : ℕ) (w : Bool → ℝ × ℝ) :
    Measurable (episodeVector (fun _ => 3) (-1) w T) :=
  episode_measurable _ _ _ _

theorem finite_integral (T : ℕ) (ν : Measure (ℕ → Bool)) [IsProbabilityMeasure ν]
    (w : Bool → ℝ × ℝ) :
    Integrable (episodeVector (fun _ => 3) (-1) w T) ν :=
  episode_integrable ν _ _ _ _

theorem singleton_finite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (T : ℕ) :
    Integrable (episodeVector (fun _ : Unit => 2) 1 (fun _ => v) T)
      (Measure.dirac (fun _ : ℕ => ())) :=
  episode_integrable _ _ _ _ _

theorem empty_meas (w : Fin 0 → ℝ) :
    Measurable (episodeVector (fun _ => 0) 2 w 3) :=
  episode_measurable _ _ _ _

end Tests.EpisodeIntegrabilityCanary

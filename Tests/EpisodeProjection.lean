import BanditRLProof.RL.EpisodeProjection

open MeasureTheory ProbabilityTheory Preorder BanditRLProof.StageControl
open scoped ProbabilityTheory
open BanditRLProof.RL.BellmanRank

namespace Tests.EpisodeProjectionCanary

theorem empty_episode (M : Model Unit Bool) :
    (episodeLaw M (Measure.dirac ()) 0 (fun _ _ => false)
      (fun _ => measurable_const)) Set.univ = 1 := by
  haveI := (episode_projection M (Measure.dirac ()) 0 (fun _ _ => false)
    (fun _ => measurable_const)).1
  exact measure_univ

theorem final_successor (M : Model ℕ Unit) (s : ℕ) (h : ℕ) :
    (episodeLaw M (Measure.dirac s) (h+1) (fun _ _ => ())
      (fun _ => measurable_const)).map (fun z => (z (Fin.last h)).2) =
      stateLaw M (Measure.dirac s) (fun _ _ => ()) (h+1) := by
  have hx := (episode_projection M (Measure.dirac s) (h+1) (fun _ _ => ())
    (fun _ => measurable_const)).2 (Fin.last h)
  have h' := congrArg Measure.snd hx
  rw [observationLaw,Measure.snd_compProd,Measure.snd,
    Measure.map_map measurable_snd (measurable_pi_apply _)] at h'
  rw [stateLaw]
  exact h'

end Tests.EpisodeProjectionCanary

import BanditRLProof.RL.DatedStateLaw

open MeasureTheory ProbabilityTheory Preorder BanditRLProof.StageControl
open scoped ProbabilityTheory
open BanditRLProof.RL.BellmanRank

namespace Tests.DatedStateLawCanary

theorem start (M : Model Bool Unit) (s : Bool) :
    (rolloutLaw M (Measure.dirac s) (fun _ _ => ()) (fun _ => measurable_const)).map
      (fun w => w 0) = Measure.dirac s := by
  have h := (dated_state_law M (Measure.dirac s) (fun _ _ => ())
    (fun _ => measurable_const)).2 0
  simpa only [stateLaw] using h

theorem time_dependent (M : Model ℕ ℕ) (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    (rolloutLaw M μ (fun h _ => h) (fun _ => measurable_const)).map
      (fun w => w (n+1)) =
      M.P n ∘ₘ (stateLaw M μ (fun h _ => h) n).map (fun s => (s,n)) := by
  rw [(dated_state_law M μ _ _).2 (n+1),stateLaw]

end Tests.DatedStateLawCanary

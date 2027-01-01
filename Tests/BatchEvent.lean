import BanditRLProof.RL.BatchEvent

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal
open BanditRLProof.RL.BellmanRank

namespace Tests.BatchEventCanary

theorem infinite_candidates (a : ℕ → ℝ) (b : ℝ) :
    MeasurableSet (batchEvent 2 (fun i (_ : Bool) => a i) (fun _y : ℝ => a) b) :=
  batch_event 2 _ _ b (fun _ => measurable_const) (fun _ => measurable_const)

theorem shared_batch :
    ((),fun i : Fin 2 => (i.val:ℝ)) ∈
      batchEvent 2 (fun b z => if b then z else -z)
        (fun (_ : Unit) (b : Bool) => if b then (1:ℝ)/2 else -1/2) 0 := by
  intro b
  cases b <;> norm_num [batchMean,Fin.sum_univ_two]

end Tests.BatchEventCanary

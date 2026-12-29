import BanditRLProof.RL.BatchExpectation

open MeasureTheory
open scoped ENNReal
open BanditRLProof.RL.BellmanRank

namespace Tests.BatchExpectationCanary

theorem mixed :
    batchMean (fun b : Bool => if b then (3:ℝ) else -1)
      (fun i : Fin 2 => decide (i.val = 0)) = 1 := by
  norm_num [batchMean,Fin.sum_univ_two]

theorem singleton {Z : Type*} (L : Z → ℝ) (z : Z) :
    batchMean L (fun _ : Fin 1 => z) = L z := by simp [batchMean]

end Tests.BatchExpectationCanary

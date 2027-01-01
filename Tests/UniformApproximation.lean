import BanditRLProof.RL.UniformApproximation

open MeasureTheory
open scoped ENNReal
open BanditRLProof.RL.BellmanRank

namespace Tests.UniformApproximationCanary

theorem above_every_cap : ¬ BddAbove (Set.range fun i : ℕ => (i:ℝ)) := by
  rintro ⟨b,hb⟩
  obtain ⟨n,hn⟩ := exists_nat_gt b
  exact (not_le.mpr hn) (hb (Set.mem_range_self n))

theorem infinite_constants (H : ℕ) :
    uniformRate H (fun _ (g : ℝ) (_ : Unit) => g) (fun _ _ => 0) := by
  intro m p hm hp _ _ _ ν _
  refine ⟨fun _ => integrable_const _,Set.univ,MeasurableSet.univ,?_,?_⟩
  · rw [measure_univ]
    exact ENNReal.ofReal_le_one.mpr (sub_le_self _ hp.le)
  intro D _ g
  simp [batchMean, mul_div_cancel_left₀ _ (by positivity : (m:ℝ) ≠ 0)]

end Tests.UniformApproximationCanary

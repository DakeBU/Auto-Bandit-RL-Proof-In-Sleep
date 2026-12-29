import BanditRLProof.RL.UniformBatches

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal
open BanditRLProof.RL.BellmanRank

namespace Tests.UniformBatchesCanary

theorem exact_rate :
    uniformRate 1 (fun (_ : ℕ) (_ : Unit) (_ : Bool) => (0:ℝ)) (fun _ _ => 0) := by
  intro m p _ hp _ _ _ ν _
  refine ⟨fun _ => integrable_const _,Set.univ,MeasurableSet.univ,?_,?_⟩
  · rw [measure_univ,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (sub_le_self _ hp.le)
  · intro D _ g
    simp [batchMean]

theorem one_batch (P : Measure Bool) [IsProbabilityMeasure P]
    (D : Bool → Fin 1 → Bool) (ν : Measure Bool) [IsProbabilityMeasure ν]
    (hf : freshBatch P id D (fun _ => ν)) :
    MeasurableSet {ω | accurate 1 1 0 (fun _ _ _ => batchMean (fun _ => (0:ℝ)) (D ω))
      (fun _ _ _ => 0) (fun _ => ())} ∧
    ENNReal.ofReal (1/2) ≤ P {ω | accurate 1 1 0
      (fun _ _ _ => batchMean (fun _ => (0:ℝ)) (D ω)) (fun _ _ _ => 0) (fun _ => ())} := by
  have hv : populationMeans 1 (fun _ (_ : Unit) (_ : Bool) => (0:ℝ))
      (fun _ _ => ν) (fun _ _ _ => 0) :=
    fun _ _ => ⟨fun _ => measurable_const,fun _ => ⟨inferInstance,fun _ _ => by simp⟩⟩
  have hb := (uniform_batches P 1 1 1 (1/2) _ _ _ _ (fun _ => id) (fun _ _ => ())
    (fun _ _ => D) Nat.one_pos Nat.one_pos Nat.one_pos (by norm_num) (by norm_num)
    exact_rate hv (fun _ _ _ _ => hf)
    (fun _ _ _ _ => batch_event _ _ _ _ (fun _ => measurable_const)
      (fun _ => measurable_const))).2
  rw [show (1:ℝ)/2 = 1-1/2 by norm_num]
  exact hb

end Tests.UniformBatchesCanary

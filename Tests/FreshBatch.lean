import BanditRLProof.RL.FreshBatch

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal
open BanditRLProof.RL.BellmanRank

namespace Tests.FreshBatchCanary

theorem history_dependent (P : Measure Bool) [IsProbabilityMeasure P] :
    freshBatch P id (fun y (_ : Fin 1) => y) Measure.dirac := by
  let f := fun (y : Bool) (_ : Fin 1) => y
  have hf : Measurable f := measurable_of_countable _
  refine ⟨Kernel.deterministic f hf,inferInstance,
    ⟨measurable_id.prodMk hf,by rw [Measure.map_id,Measure.compProd_deterministic];rfl⟩,?_⟩
  filter_upwards with y
  rw [Kernel.deterministic_apply]
  symm
  apply Measure.pi_eq
  intro s _
  rw [Fintype.prod_unique]
  have he : f y ∈ Set.univ.pi s ↔ y ∈ s default :=
    ⟨fun h => h default (Set.mem_univ _),fun h i _ => by rw [Subsingleton.elim i default];exact h⟩
  rw [Measure.dirac_apply,Measure.dirac_apply]
  by_cases hy : y ∈ s default
  · rw [Set.indicator_of_mem (he.mpr hy),Set.indicator_of_mem hy];rfl
  · rw [Set.indicator_of_notMem (mt he.mp hy),Set.indicator_of_notMem hy]

theorem one_observation (P : Measure Bool) [IsProbabilityMeasure P] :
    P[batchMean (m := 1) (fun y : Bool => if y then (1:ℝ) else 0) ∘
      (fun y (_ : Fin 1) => y) | MeasurableSpace.comap id (inferInstance : MeasurableSpace Bool)] =ᵐ[P]
      (fun y : Bool => if y then (1:ℝ) else 0) := by
  let L := fun y : Bool => if y then (1:ℝ) else 0
  have hi (ν : Measure Bool) [IsProbabilityMeasure ν] : Integrable L ν := by
    apply Integrable.of_bound (measurable_of_countable L).aestronglyMeasurable 1
    filter_upwards with y
    cases y <;> simp [L]
  apply (fresh_mean 1 P id _ Measure.dirac L Nat.one_pos (fun y => inferInstance)
    (history_dependent P) (measurable_of_countable _) hi).2.trans
  filter_upwards with y
  rw [integral_dirac]
  rfl

end Tests.FreshBatchCanary

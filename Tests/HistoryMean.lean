import BanditRLProof.RL.HistoryMean

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal
open BanditRLProof.RL.BellmanRank

namespace Tests.HistoryMeanCanary

theorem deterministic_data {Ω B : Type*} [MeasurableSpace Ω] [MeasurableSpace B]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : Ω → B) (hd : Measurable D)
    (L : B → ℝ) (hl : Measurable L) (hi : Integrable (L ∘ D) P) :
    P[L ∘ D | MeasurableSpace.comap id ‹MeasurableSpace Ω›] =ᵐ[P] L ∘ D := by
  have hj : MeasurePreserving (fun ω => (id ω,D ω)) P
      (P.map id ⊗ₘ Kernel.deterministic D hd) :=
    ⟨measurable_id.prodMk hd,by rw [Measure.map_id,Measure.compProd_deterministic];rfl⟩
  apply (history_mean P id D _ L hj hl hi).trans
  filter_upwards with ω
  rw [Kernel.deterministic_apply]
  exact integral_dirac' L _ hl.stronglyMeasurable

theorem unit_test (K : Kernel Bool Unit) [IsMarkovKernel K] (P : Measure Bool)
    [IsProbabilityMeasure P] :
    Integrable (fun y => ∫ _b, (1:ℝ) ∂K y) P :=
  kernel_mean_integrable P K (fun _ => 1) measurable_const (integrable_const _)

end Tests.HistoryMeanCanary

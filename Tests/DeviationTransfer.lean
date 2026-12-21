import BanditRLProof.RL.DeviationTransfer

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open BanditRLProof.RL.UniformLoss

namespace Tests.DeviationTransferCanary

theorem exact_replacement {Z : Type*} [MeasurableSpace Z] (ν : Measure Z)
    [IsProbabilityMeasure ν] (D : Fin 3 → Z) (f g : Z → ℝ) (hf : Integrable f ν)
    (hg : Integrable g ν) (h : ∀ z, f z = g z) :
    deviation ν f D ≤ deviation ν g D := by
  simpa using deviation_transfer ν D f g 0 (by decide) le_rfl hf hg (by simp [h])

theorem two_costs {Z : Type*} [MeasurableSpace Z] (ν : Measure Z)
    [IsProbabilityMeasure ν] (D : Fin 4 → Z) (f g : Z → ℝ) (hf : Integrable f ν)
    (hg : Integrable g ν) (h : ∀ z, |f z - g z| ≤ 1/4) :
    deviation ν f D ≤ deviation ν g D + 1/2 := by
  have ht := deviation_transfer ν D f g (1/4) (by decide) (by norm_num) hf hg h
  linarith

end Tests.DeviationTransferCanary

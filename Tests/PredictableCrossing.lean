import BanditRLProof.RL.PredictableCrossing

open MeasureTheory ProbabilityTheory Matrix BanditRLProof.OFUL
open scoped NNReal ENNReal
open BanditRLProof.RL.SelfNormalized

namespace Tests.PredictableCrossingCanary

theorem initial_hit {Ω : Type*} (x : ℕ → Ω → Fin 1 → ℝ) (e : ℕ → Ω → ℝ)
    (c : ℕ → ℝ≥0) (w : Ω) :
    (ENNReal.ofReal 1)⁻¹ ≤ finiteHorizonDetRatioInvGramExponential 1 x e c 0 w := by
  have hg : finiteHorizonVarianceGram x c 0 w = 0 := by
    ext j k
    simp [finiteHorizonVarianceGram,prefixFeatureGram]
  have hz : finiteHorizonNoiseScore x e 0 w = 0 := by
    ext j
    simp [finiteHorizonNoiseScore]
  simp [finiteHorizonDetRatioInvGramExponential,hg,hz]

theorem weighted_stop (k : ℕ) :
    let x : ℕ → Unit → Fin 1 → ℝ := fun i _ _ => if i = 0 then 3 else 0
    let e : ℕ → Unit → ℝ := fun _ _ => 5
    let c : ℕ → ℝ≥0 := fun _ => 4
    (1 + finiteHorizonVarianceGram x c 1 ()) 0 0 = 37 ∧
    WithLp.ofLp (finiteHorizonNoiseScore x e 1 ()) 0 = 15 ∧
    finiteHorizonDetRatioInvGramExponential 1 x e c (k+1) () =
      finiteHorizonDetRatioInvGramExponential 1 x e c 1 () := by
  intro x e c
  refine ⟨?_,?_,freeze 1 x x e e c 1 (k+1) () (by omega) (fun _ _ => rfl)
    (fun _ _ => rfl) ?_⟩
  · have hs : Real.sqrt 4 = 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    norm_num [finiteHorizonVarianceGram,prefixFeatureGram,varianceWeightedFeature,x,c,hs]
  · norm_num [finiteHorizonNoiseScore,x,e]
  · intro i hi _
    ext j
    simp [x,show i ≠ 0 by omega]

end Tests.PredictableCrossingCanary

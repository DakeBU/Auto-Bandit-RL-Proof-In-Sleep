import BanditRLProof.RL.HitDeviation

namespace Tests.HitDeviationCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory ProbabilityTheory BanditRLProof.RL.ScalarConcentration BanditRLProof.RL.TabularExploration

theorem small_indicator_case {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure (Fin 1)) [IsProbabilityMeasure ν] (X : Ω → Fin 1)
    (hm : Measurable X) (hp : μ.map X = ν) :
    let Y := fun ω => if X ω = (0 : Fin 1) then (1:ℝ) else 0
    Measurable Y ∧ (∫ ω, Y ω ∂μ) = ν.real {(0 : Fin 1)} ∧ variance Y μ ≤ ν.real {(0 : Fin 1)} ∧
      ∀ ω, |Y ω - ν.real {(0 : Fin 1)}| ≤ 1 := by
  exact hit_stats μ ν X hm hp 0

theorem large_indicator_case {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure (Fin 2)) [IsProbabilityMeasure ν] (X : Ω → Fin 2)
    (hm : Measurable X) (hp : μ.map X = ν) :
    let Y := fun ω => if X ω = (1 : Fin 2) then (1:ℝ) else 0
    Measurable Y ∧ (∫ ω, Y ω ∂μ) = ν.real {(1 : Fin 2)} ∧ variance Y μ ≤ ν.real {(1 : Fin 2)} ∧
      ∀ ω, |Y ω - ν.real {(1 : Fin 2)}| ≤ 1 := by
  exact hit_stats μ ν X hm hp 1

theorem small_tail_case {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure (Fin 1)) [IsProbabilityMeasure ν] (X : ℕ → Ω → Fin 1) (hm : ∀ i < 1, Measurable (X i))
    (hi : iIndepFun (fun i : Fin 1 => X i.val) μ) (hp : ∀ i < 1, μ.map (X i) = ν)
    (d : ℝ) (hd : 0 < d) (hu : d < 1) :
    let p := ν.real {(0 : Fin 1)}
    let L := Real.log (2/d)
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - d ≤ μ.real E ∧
      ∀ ω ∈ E, |streamWeight (fun i => X i ω) 1 (0 : Fin 1) - p| ≤
        Real.sqrt (2*p*L/1) + 2*L/(3*1) := by
  simpa only [Nat.cast_one] using hit_tail (n:=1) μ ν X (by decide) hm hi hp 0 d hd hu

theorem large_tail_case {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure (Fin 2)) [IsProbabilityMeasure ν] (X : ℕ → Ω → Fin 2) (hm : ∀ i < 5, Measurable (X i))
    (hi : iIndepFun (fun i : Fin 5 => X i.val) μ) (hp : ∀ i < 5, μ.map (X i) = ν)
    (d : ℝ) (hd : 0 < d) (hu : d < 1) :
    let p := ν.real {(1 : Fin 2)}
    let L := Real.log (2/d)
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - d ≤ μ.real E ∧
      ∀ ω ∈ E, |streamWeight (fun i => X i ω) 5 (1 : Fin 2) - p| ≤
        Real.sqrt (2*p*L/5) + 2*L/(3*5) := by
  exact hit_tail (n:=5) μ ν X (by decide) hm hi hp 1 d hd hu

theorem small_weaken_case (p L : ℝ) (hp : 0 ≤ p) (hl : 0 ≤ L) :
    Real.sqrt (2*p*L/1) + 2*L/(3*1) ≤ coordinateRadius p L 1 := by
  simpa only [Nat.cast_one] using coordinate_loosen p L 1 hp hl (by decide)

theorem large_weaken_case (p L : ℝ) (hp : 0 ≤ p) (hl : 0 ≤ L) :
    Real.sqrt (2*p*L/5) + 2*L/(3*5) ≤ coordinateRadius p L 5 := by
  exact coordinate_loosen p L 5 hp hl (by decide)

theorem small_prefix_case {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure (Fin 1)) [IsProbabilityMeasure ν] (X : ℕ → Ω → Fin 1) (hm : ∀ i < 1, Measurable (X i))
    (hi : iIndepFun (fun i : Fin 1 => X i.val) μ) (hp : ∀ i < 1, μ.map (X i) = ν)
    (d : ℝ) (hd : 0 < d) (hu : d < 1) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - d ≤ μ.real E ∧
      ∀ ω ∈ E, |streamWeight (fun i => X i ω) 1 (0 : Fin 1) - ν.real {(0 : Fin 1)}| ≤
        coordinateRadius (ν.real {(0 : Fin 1)}) (Real.log (2/d)) 1 := by
  exact coordinate_prefix (n:=1) μ ν X (by decide) hm hi hp 0 d hd hu

theorem large_prefix_case {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure (Fin 2)) [IsProbabilityMeasure ν] (X : ℕ → Ω → Fin 2) (hm : ∀ i < 5, Measurable (X i))
    (hi : iIndepFun (fun i : Fin 5 => X i.val) μ) (hp : ∀ i < 5, μ.map (X i) = ν)
    (d : ℝ) (hd : 0 < d) (hu : d < 1) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - d ≤ μ.real E ∧
      ∀ ω ∈ E, |streamWeight (fun i => X i ω) 5 (1 : Fin 2) - ν.real {(1 : Fin 2)}| ≤
        coordinateRadius (ν.real {(1 : Fin 2)}) (Real.log (2/d)) 5 := by
  exact coordinate_prefix (n:=5) μ ν X (by decide) hm hi hp 1 d hd hu

end Tests.HitDeviationCanary

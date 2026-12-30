import BanditRLProof.RL.ValueDeviation

namespace Tests.ValueDeviationCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration

theorem initial_stream_pair (y : ℕ → Fin 2) (v : Fin 2 → ℝ) :
    (∑ z, streamWeight y 2 z * v z) = (∑ i : Fin 2, v (y i.val)) / 2 := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    stream_expectation 2 (by decide) y v

theorem later_stream_pair (y : ℕ → Fin 3) (v : Fin 3 → ℝ) :
    (∑ z, streamWeight y 4 z * v z) = (∑ i : Fin 4, v (y i.val)) / 4 := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    stream_expectation 4 (by decide) y v

theorem initial_fixed_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure (Fin 2)) (Y : ℕ → Ω → Fin 2)
    (hm : ∀ i < 2, Measurable (Y i))
    (hi : ProbabilityTheory.iIndepFun (fun i : Fin 2 => Y i.val) μ)
    (hp : ∀ i < 2, μ.map (Y i) = ν)
    (v : Fin 2 → ℝ)
    (hv : ∀ z, v z ∈ Set.Icc 0 (2:ℝ)) :
    μ.real {ω | (1/4) ≤ |(∑ z, streamWeight (fun i => Y i ω) 2 z * v z) - ∫ z, v z ∂ν|} ≤
      2 * Real.exp (-(2*(2:ℝ)*(1/4)^2)/(2:ℝ)^2) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    bounded_prefix_tail 2 (by decide) μ ν Y hm hi hp v 2 (by decide) hv (1/4) (by norm_num)

theorem later_fixed_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure (Fin 3)) (Y : ℕ → Ω → Fin 3)
    (hm : ∀ i < 4, Measurable (Y i))
    (hi : ProbabilityTheory.iIndepFun (fun i : Fin 4 => Y i.val) μ)
    (hp : ∀ i < 4, μ.map (Y i) = ν)
    (v : Fin 3 → ℝ)
    (hv : ∀ z, v z ∈ Set.Icc 0 (4:ℝ)) :
    μ.real {ω | (3/2) ≤ |(∑ z, streamWeight (fun i => Y i ω) 4 z * v z) - ∫ z, v z ∂ν|} ≤
      2 * Real.exp (-(2*(4:ℝ)*(3/2)^2)/(4:ℝ)^2) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    bounded_prefix_tail 4 (by decide) μ ν Y hm hi hp v 4 (by decide) hv (3/2) (by norm_num)

theorem initial_fixed_constant :
    2 * Real.exp (-(2*(2:ℝ)*(valueRadius 2 (tabularLog 2 1 2 3 (1/2)) 2)^2)/(2:ℝ)^2) ≤
      ((1/2)/2) / ((2:ℝ)*1*2*3) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    fixed_value_budget (S := 2) (A := 1) 2 3 (1/2) 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)

theorem later_fixed_constant :
    2 * Real.exp (-(2*(4:ℝ)*(valueRadius 4 (tabularLog 3 2 4 7 (1/8)) 4)^2)/(4:ℝ)^2) ≤
      ((1/8)/2) / ((3:ℝ)*2*4*7) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    fixed_value_budget (S := 3) (A := 2) 4 7 (1/8) 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)

theorem initial_fixed_draw {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure (Fin 2)) (Y : ℕ → Ω → Fin 2)
    (hm : ∀ i < 2, Measurable (Y i))
    (hi : ProbabilityTheory.iIndepFun (fun i : Fin 2 => Y i.val) μ)
    (hp : ∀ i < 2, μ.map (Y i) = ν)
    (v : Fin 2 → ℝ)
    (hv : ∀ z, v z ∈ Set.Icc 0 (2:ℝ)) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - ((1/2)/2) / ((2:ℝ)*1*2*3) ≤ μ.real E ∧
      ∀ ω ∈ E, |(∑ z, streamWeight (fun i => Y i ω) 2 z * v z) - ∫ z, v z ∂ν| ≤ valueRadius 2 (tabularLog 2 1 2 3 (1/2)) 2 := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    fixed_value_event 2 (by decide) μ ν Y hm hi hp v 2 (by decide) hv (A := 1) (K := 3) (1/2) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)

theorem later_fixed_draw {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure (Fin 3)) (Y : ℕ → Ω → Fin 3)
    (hm : ∀ i < 4, Measurable (Y i))
    (hi : ProbabilityTheory.iIndepFun (fun i : Fin 4 => Y i.val) μ)
    (hp : ∀ i < 4, μ.map (Y i) = ν)
    (v : Fin 3 → ℝ)
    (hv : ∀ z, v z ∈ Set.Icc 0 (4:ℝ)) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - ((1/8)/2) / ((3:ℝ)*2*4*7) ≤ μ.real E ∧
      ∀ ω ∈ E, |(∑ z, streamWeight (fun i => Y i ω) 4 z * v z) - ∫ z, v z ∂ν| ≤ valueRadius 4 (tabularLog 3 2 4 7 (1/8)) 4 := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    fixed_value_event 4 (by decide) μ ν Y hm hi hp v 4 (by decide) hv (A := 2) (K := 7) (1/8) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)

end Tests.ValueDeviationCanary

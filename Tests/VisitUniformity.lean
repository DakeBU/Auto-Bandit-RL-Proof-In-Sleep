import BanditRLProof.RL.VisitUniformity
import Tests.VisitPrefix
import Tests.VisitDeviation

namespace Tests.VisitUniformityCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.VisitPrefixCanary
open Tests.VisitDeviationCanary

theorem empty_family {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 ≤ μ.real E ∧ ∀ _ω ∈ E, ∀ _i : Fin 0, False := by
  simpa only [Fintype.card_fin,Nat.cast_zero,zero_mul,sub_zero] using
    simultaneous_events μ 1 (fun (_ : Fin 0) _ => False) (fun i => Fin.elim0 i)

theorem two_certain {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 ≤ μ.real E ∧ ∀ _ω ∈ E, ∀ _i : Fin 2, True := by
  simpa only [mul_zero,sub_zero] using
    simultaneous_events μ 0 (fun (_ : Fin 2) _ => True)
      (fun _ => ⟨Set.univ,MeasurableSet.univ,by simp,by simp⟩)

theorem every_length (M : Model (Fin 2) (Fin 1))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin 2 × Fin 1 → ℕ → Ω → Fin 2)
    (hm : ∀ h < 1, ∀ p i, i < 3 → Measurable (X h p i))
    (hi : ∀ h < 1, ∀ p n, 0 < n → n ≤ 3 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 1, ∀ p i, i < 3 → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - ((1/2)/2) / 1 ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ n, 0 < n → n ≤ 3 →
        ∀ p, (∑ z, |(M.P 0 p).real {z} - streamWeight (fun i => X 0 p i ω) n z|) ≤
          visitRadius 2 (tabularLog 2 1 1 3 (1/2)) n := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    sample_size_event (S := 2) (A := 1) 1 3 (1/2) M μ X
      (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) hm hi hp 0 (by decide)

theorem later_lengths (M : Model (Fin 3) (Fin 1))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin 3 × Fin 1 → ℕ → Ω → Fin 3)
    (hm : ∀ h < 2, ∀ p i, i < 5 → Measurable (X h p i))
    (hi : ∀ h < 2, ∀ p n, 0 < n → n ≤ 5 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 2, ∀ p i, i < 5 → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - ((1/8)/2) / 2 ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ n, 0 < n → n ≤ 5 →
        ∀ p, (∑ z, |(M.P 1 p).real {z} - streamWeight (fun i => X 1 p i ω) n z|) ≤
          visitRadius 3 (tabularLog 3 1 2 5 (1/8)) n := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    sample_size_event (S := 3) (A := 1) 2 5 (1/8) M μ X
      (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) hm hi hp 1 (by decide)

theorem all_first (M : Model (Fin 2) (Fin 1))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin 2 × Fin 1 → ℕ → Ω → Fin 2)
    (hm : ∀ h < 1, ∀ p i, i < 3 → Measurable (X h p i))
    (hi : ∀ h < 1, ∀ p n, 0 < n → n ≤ 3 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 1, ∀ p i, i < 3 → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - (1/2)/2 ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ h < 1, ∀ n, 0 < n → n ≤ 3 →
        ∀ p, (∑ z, |(M.P h p).real {z} - streamWeight (fun i => X h p i ω) n z|) ≤
          visitRadius 2 (tabularLog 2 1 1 3 (1/2)) n :=
  prefix_event (S := 2) (A := 1) 1 3 (1/2) M μ X
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) hm hi hp

theorem all_later (M : Model (Fin 3) (Fin 1))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin 3 × Fin 1 → ℕ → Ω → Fin 3)
    (hm : ∀ h < 2, ∀ p i, i < 5 → Measurable (X h p i))
    (hi : ∀ h < 2, ∀ p n, 0 < n → n ≤ 5 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 2, ∀ p i, i < 5 → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - (1/8)/2 ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ h < 2, ∀ n, 0 < n → n ≤ 5 →
        ∀ p, (∑ z, |(M.P h p).real {z} - streamWeight (fun i => X h p i ω) n z|) ≤
          visitRadius 3 (tabularLog 3 1 2 5 (1/8)) n :=
  prefix_event (S := 3) (A := 1) 2 5 (1/8) M μ X
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) hm hi hp

theorem constant_zero (ν : Measure (Fin 2)) [IsProbabilityMeasure ν] (q : Fin 2 → ℝ)
    (d : ℝ) (hq : ∑ z, |ν.real {z} - q z| ≤ d) :
    |(∑ z, q z * (0:ℝ)) - ∫ _z, (0:ℝ) ∂ν| ≤ 0 * d :=
  row_integral_error ν q (fun _ => 0) 0 d le_rfl (by simp) hq

theorem two_signed_values (ν : Measure (Fin 2)) [IsProbabilityMeasure ν] (q : Fin 2 → ℝ)
    (d : ℝ) (hq : ∑ z, |ν.real {z} - q z| ≤ d) :
    let v : Fin 2 → ℝ := fun z => if z = 0 then -2 else 2
    |(∑ z, q z * v z) - ∫ z, v z ∂ν| ≤ 2 * d := by
  intro v
  exact row_integral_error ν q v 2 d (by norm_num)
    (by intro z; dsimp [v]; split <;> norm_num) hq

end Tests.VisitUniformityCanary

import BanditRLProof.RL.VisitDeviation
import Tests.VisitPrefix

namespace Tests.VisitDeviationCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.VisitPrefixCanary

theorem small_log :
    Real.log (2 * ((2:ℝ) * 1 * 1 * 3) / ((1/2)/2)) ≤ 2 * tabularLog 2 1 1 3 (1/2) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    visit_log_split (S := 2) (A := 1) 1 3 (1/2)
      (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)

theorem later_log :
    Real.log (2 * ((3:ℝ) * 1 * 2 * 5) / ((1/8)/2)) ≤ 2 * tabularLog 3 1 2 5 (1/8) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    visit_log_split (S := 3) (A := 1) 2 5 (1/8)
      (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)

theorem small_budget :
    (2:ℝ) * 1 * 2^2 * Real.exp (-(1:ℝ) * (visitRadius 2 (tabularLog 2 1 1 3 (1/2)) 1)^2 / 2) ≤
      ((1/2)/2) / ((1:ℝ)*3) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    prefix_sign_budget (S := 2) (A := 1) 1 3 (1/2) 1 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)

theorem later_budget :
    (3:ℝ) * 1 * 2^3 * Real.exp (-(2:ℝ) * (visitRadius 3 (tabularLog 3 1 2 5 (1/8)) 2)^2 / 2) ≤
      ((1/8)/2) / ((2:ℝ)*5) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    prefix_sign_budget (S := 3) (A := 1) 2 5 (1/8) 2 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)

theorem small_row (M : Model (Fin 2) (Fin 1))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin 2 × Fin 1 → ℕ → Ω → Fin 2)
    (hm : ∀ h < 1, ∀ p i, i < 3 → Measurable (X h p i))
    (hi : ∀ h < 1, ∀ p n, 0 < n → n ≤ 3 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 1, ∀ p i, i < 3 → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - ((1/2)/2) / ((1:ℝ)*3) ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ p, (∑ z, |(M.P 0 p).real {z} - streamWeight (fun i => X 0 p i ω) 1 z|) ≤
          visitRadius 2 (tabularLog 2 1 1 3 (1/2)) 1 := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    fixed_row_event (S := 2) (A := 1) 1 3 (1/2) M μ X
      (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) hm hi hp 0 1 (by decide) (by decide) (by decide)

theorem later_row (M : Model (Fin 3) (Fin 1))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin 3 × Fin 1 → ℕ → Ω → Fin 3)
    (hm : ∀ h < 2, ∀ p i, i < 5 → Measurable (X h p i))
    (hi : ∀ h < 2, ∀ p n, 0 < n → n ≤ 5 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 2, ∀ p i, i < 5 → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - ((1/8)/2) / ((2:ℝ)*5) ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ p, (∑ z, |(M.P 1 p).real {z} - streamWeight (fun i => X 1 p i ω) 2 z|) ≤
          visitRadius 3 (tabularLog 3 1 2 5 (1/8)) 2 := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    fixed_row_event (S := 3) (A := 1) 2 5 (1/8) M μ X
      (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) hm hi hp 1 2 (by decide) (by decide) (by decide)

end Tests.VisitDeviationCanary

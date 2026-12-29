import Mathlib.Probability.Martingale.Basic
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, printed pp. 26–27, PDF pp. 38–39.
The one-step definitions agree with the library predicates on the full natural time axis. Subtracting nondecreasing adapted integrable deductions yields a supermartingale.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

noncomputable section
namespace BanditRL.OnlineBetting

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem definition_3_6 (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (Z : ℕ → Ω → ℝ) :
    Martingale Z F μ ↔ (∀ i, Measurable[F i] (Z i)) ∧
      (∀ i, (∫⁻ ω, ‖Z i ω‖ₑ ∂μ) < ⊤) ∧
      ∀ i, μ[Z (i + 1) | F i] =ᵐ[μ] Z i := by
  constructor
  · intro h
    exact ⟨fun i => (h.stronglyMeasurable i).measurable, fun i => (h.integrable i).2,
      fun i => h.condExp_ae_eq (Nat.le_succ i)⟩
  · rintro ⟨ha, hi, he⟩
    exact martingale_nat (fun i => (ha i).stronglyMeasurable)
      (fun i => ⟨((ha i).mono (F.le i) le_rfl).aestronglyMeasurable, hi i⟩) (fun i => (he i).symm)

theorem definition_3_7 (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (Z : ℕ → Ω → ℝ) :
    Supermartingale Z F μ ↔ (∀ i, Measurable[F i] (Z i)) ∧
      (∀ i, (∫⁻ ω, ‖Z i ω‖ₑ ∂μ) < ⊤) ∧
      ∀ i, μ[Z (i + 1) | F i] ≤ᵐ[μ] Z i := by
  constructor
  · intro h
    exact ⟨fun i => (h.stronglyMeasurable i).measurable, fun i => (h.integrable i).2,
      fun i => h.condExp_ae_le (Nat.le_succ i)⟩
  · rintro ⟨ha, hi, he⟩
    exact supermartingale_nat (fun i => (ha i).stronglyMeasurable)
      (fun i => ⟨((ha i).mono (F.le i) le_rfl).aestronglyMeasurable, hi i⟩) he

theorem discard_gain (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (Z : ℕ → Ω → ℝ)
    (hz : Martingale Z F μ) (D : ℕ → Ω → ℝ)
    (hd : ∀ t, Measurable[F t] (D t)) (hi : ∀ t, Integrable (D t) μ)
    (hm : ∀ t, D t ≤ᵐ[μ] D (t + 1)) :
    Supermartingale (fun t ω => Z t ω - D t ω) F μ := by
  refine supermartingale_nat (fun t => (hz.stronglyMeasurable t).sub (hd t).stronglyMeasurable)
    (fun t => (hz.integrable t).sub (hi t)) ?_
  intro t
  have he := condExp_sub (m := F t) (hz.integrable (t + 1)) (hi (t + 1))
  have hD := condExp_mono (m := F t) (hi t) (hi (t + 1)) (hm t)
  rw [condExp_of_stronglyMeasurable (F.le _) (hd t).stronglyMeasurable (hi t)] at hD
  filter_upwards [he, hz.condExp_ae_eq (Nat.le_succ t), hD] with ω h hZ hW
  change μ[Z (t + 1) - D (t + 1) | F t] ω ≤ Z t ω - D t ω
  rw [h, Pi.sub_apply, hZ]
  exact sub_le_sub_left hW _

end BanditRL.OnlineBetting

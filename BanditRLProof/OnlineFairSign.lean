import Mathlib.Probability.Martingale.Basic
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, printed pp. 26–27, PDF pp. 38–39.
The history has exactly t outcomes. Its sigma algebra is the comap of the prefix. A fair sign has zero mean.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

noncomputable section
namespace BanditRL.OnlineBetting

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

def past (c : ℕ → Ω → Bool) (t : ℕ) (ω : Ω) : Fin t → Bool :=
  fun i => c i.val ω

def signedOutcome (b : Bool) : ℝ := if b then 1 else -1

theorem past_filtration (c : ℕ → Ω → Bool) (hc : ∀ i, Measurable (c i)) :
    ∃ F : Filtration ℕ mΩ, ∀ i, F i = MeasurableSpace.comap (past c i) inferInstance := by
  let A := fun i => MeasurableSpace.comap (past c i) inferInstance
  have read (i : ℕ) : Measurable[A i] (past c i) := Measurable.of_comap_le le_rfl
  have inc : Monotone A := by
    intro i j hij
    apply measurable_iff_comap_le.mp
    refine @measurable_pi_lambda Ω (Fin i) (fun _ => Bool) (A j) _ (past c i) fun k => ?_
    exact (measurable_pi_apply (Fin.castLE hij k)).comp (read j)
  have bounded (i : ℕ) : A i ≤ mΩ :=
    measurable_iff_comap_le.mp (measurable_pi_lambda _ fun k => hc k.val)
  exact ⟨⟨A, inc, bounded⟩, fun _ => rfl⟩

theorem fair_signed_mean (μ : Measure Ω) [IsProbabilityMeasure μ] (b : Ω → Bool)
    (hb : Measurable b) (hf : μ.real {ω | b ω = true} = 1/2) :
    Integrable (fun ω => signedOutcome (b ω)) μ ∧
      (∫ ω, signedOutcome (b ω) ∂μ) = 0 := by
  let S := {ω | b ω = true}
  have hs : MeasurableSet S := hb (measurableSet_singleton true)
  have he : (fun ω => signedOutcome (b ω)) =
      (fun ω => (2 : ℝ) * S.indicator 1 ω - 1) := by
    funext ω
    by_cases h : b ω = true <;> norm_num [S, signedOutcome, Set.indicator, h]
  have hi : Integrable (fun ω => (2 : ℝ) * S.indicator 1 ω) μ :=
    ((integrable_const (1 : ℝ)).indicator hs).const_mul _
  rw [he]
  refine ⟨hi.sub (integrable_const _), ?_⟩
  rw [integral_sub hi (integrable_const _), integral_const_mul,
    integral_indicator_one hs, show μ.real S = 1/2 from hf, integral_const]
  norm_num

end BanditRL.OnlineBetting

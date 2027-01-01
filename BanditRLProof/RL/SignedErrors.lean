import BanditRLProof.RL.PolicyMean
import BanditRLProof.RL.PredictionMean

/-!
Agarwal et al., June 27, 2026. Lemma 8.16, p. 105. The prediction minus actual policy
return is the signed sum of diagonal errors, under either convention.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem prediction_integrable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ]
    {H : ℕ} {π : ℕ → S → A} {q : ℕ → S × A → ℝ} (hc : consistent H q π)
    (hi : ∀ h < H, Integrable (Function.uncurry (residual M H h q))
      (observationLaw M μ h π π)) (h : ℕ) (hh : h ≤ H) :
    Integrable (predicted H q h) (stateLaw M μ π h) := by
  induction hh using Nat.decreasingInduction with
  | self => simp [predicted]
  | of_succ i hlt ih => exact (prediction_mean M μ H i π q hlt hc (hi i hlt) ih).1

theorem signed_errors :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : Model S A) (s : S) (H : ℕ) (π : ℕ → S → A)
    (q : ℕ → S × A → ℝ) (hc : consistent H q π),
    (∀ h < H, Integrable (Function.uncurry (residual M H h q))
      (observationLaw M (Measure.dirac s) h π π)) →
    let gap := predicted H q 0 s - returnAt M H π hc.1 0 s
    gap = (∑ h ∈ Finset.range H, qError M (Measure.dirac s) H h π q) ∧
    gap = (∑ h ∈ Finset.range H, vError M (Measure.dirac s) H h π π q) := by
  intro S A _ _ _ M s H π q hc hi gap
  let μ := Measure.dirac s
  let D := fun h => (∫ x, predicted H q h x ∂stateLaw M μ π h) -
    ∫ x, returnAt M H π hc.1 h x ∂stateLaw M μ π h
  have hD (h : ℕ) (hh : h < H) : D h - D (h+1) = qError M μ H h π q := by
    have hu := prediction_integrable M μ hc hi (h+1) hh
    unfold D
    rw [(prediction_mean M μ H h π q hh hc (hi h hh) hu).2,policy_mean M μ H π hc.1 h hh]
    abel
  have hz : D H = 0 := by
    have he : returnAt M H π hc.1 H = fun _ => 0 := funext (dated_return M H π hc.1).2.1
    simp [D,he,predicted]
  have h0 : D 0 = gap := by
    unfold D μ
    rw [stateLaw,integral_dirac' _ _ (predicted_measurable hc 0).stronglyMeasurable,
      integral_dirac' _ _ (return_measurable M H π hc.1 0).stronglyMeasurable]
  have hq : gap = ∑ h ∈ Finset.range H, qError M μ H h π q := by
    rw [← h0,← sub_zero (D 0),← hz,← Finset.sum_range_sub' D H]
    exact Finset.sum_congr rfl fun h he => hD h (Finset.mem_range.mp he)
  refine ⟨hq,hq.trans ?_⟩
  exact Finset.sum_congr rfl fun h he =>
    (error_actions M μ H h (Finset.mem_range.mp he) π π q hc.1 hc).2.2

end BanditRLProof.RL.BellmanRank

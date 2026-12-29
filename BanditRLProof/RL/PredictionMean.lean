import BanditRLProof.RL.DiagonalLaw
import Mathlib.Tactic.Abel

/-!
Agarwal et al., June 27, 2026. Lemma 8.16, p. 105. Integrability of the next prediction and
the diagonal loss implies integrability of the current prediction.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem diagonal_scores {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] (M : Model S A) (μ : Measure S) {H : ℕ} {π : ℕ → S → A}
    {q : ℕ → S × A → ℝ} (hc : consistent H q π) (h : ℕ) (hh : h < H)
    (hi : Integrable (q h) (pairLaw M μ π h)) :
    Integrable (predicted H q h) (stateLaw M μ π h) ∧
    (∫ s, predicted H q h s ∂stateLaw M μ π h) = ∫ z, q h z ∂pairLaw M μ π h := by
  have hm : Measurable (fun s => (s,π h s)) := measurable_id.prodMk (hc.1 h)
  rw [show predicted H q h = fun s => q h (s,π h s) from funext (predicted_greedy hc h hh)]
  exact ⟨hi.comp_measurable hm,(integral_map hm.aemeasurable hi.1).symm⟩

theorem prediction_mean :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ] (H h : ℕ)
    (π : ℕ → S → A) (q : ℕ → S × A → ℝ), h < H → consistent H q π →
    Integrable (Function.uncurry (residual M H h q)) (observationLaw M μ h π π) →
    Integrable (predicted H q (h+1)) (stateLaw M μ π (h+1)) →
    Integrable (predicted H q h) (stateLaw M μ π h) ∧
    (∫ s, predicted H q h s ∂stateLaw M μ π h) = qError M μ H h π q +
      (∫ z, M.r h z ∂pairLaw M μ π h) +
        ∫ y, predicted H q (h+1) y ∂stateLaw M μ π (h+1) := by
  intro S A _ _ _ M μ _ H h π q hh hc hl hy
  let ν := observationLaw M μ h π π
  let L := Function.uncurry (residual M H h q)
  let v := predicted H q (h+1)
  obtain ⟨hx,hn,_⟩ := diagonal_law M μ π hc.1 h
  haveI := (occupancy_laws M μ π hc.1 h).2.1
  have hr := (finite_mean (M.meas h) (M.bounds h) (pairLaw M μ π h)).1
  have her : Integrable (M.r h) (ν.map Prod.fst) := hx.symm ▸ hr
  have hev : Integrable v (ν.map Prod.snd) := hn.symm ▸ hy
  have ha := her.comp_measurable measurable_fst
  have hb := hev.comp_measurable measurable_snd
  have eq : q h ∘ Prod.fst = (fun z : (S × A) × S => L z + M.r h z.1 + v z.2) := by
    funext z
    change q h z.1 = q h z.1 - M.r h z.1 - v z.2 + M.r h z.1 + v z.2
    abel
  have hqi : Integrable (q h) (ν.map Prod.fst) := by
    rw [integrable_map_measure (hc.2 h hh).1.aestronglyMeasurable measurable_fst.aemeasurable,eq]
    exact (hl.add ha).add hb
  have hqp : Integrable (q h) (pairLaw M μ π h) := hx ▸ hqi
  obtain ⟨hi,he⟩ := diagonal_scores M μ hc h hh hqp
  refine ⟨hi,he.trans ?_⟩
  have hL := (sample_errors M μ H h hh π π q hc.1 hc).2.2.2 hl
  rw [← hL,← hx,← hn,integral_map measurable_fst.aemeasurable hqi.1,
    integral_map measurable_fst.aemeasurable her.1,integral_map measurable_snd.aemeasurable hev.1]
  change (∫ z, (q h ∘ Prod.fst) z ∂ν) = _
  rw [eq]
  exact (integral_add (hl.add ha) hb).trans
    (congrArg (fun a => a + ∫ z, v z.2 ∂ν) (integral_add hl ha))

end BanditRLProof.RL.BellmanRank

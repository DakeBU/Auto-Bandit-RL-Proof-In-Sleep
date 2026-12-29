import BanditRLProof.RL.ErrorObservations

/-!
Agarwal et al., June 27, 2026. Lemma 8.16, p. 105. Recover the pair, next state and current
state laws of a one-step observation using the same policy throughout.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem diagonal_law :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ]
    (π : ℕ → S → A), (∀ i, Measurable (π i)) → ∀ h,
    let ν := observationLaw M μ h π π
    ν.map Prod.fst = pairLaw M μ π h ∧ ν.map Prod.snd = stateLaw M μ π (h+1) ∧
      ν.map (fun z => z.1.1) = stateLaw M μ π h := by
  intro S A _ _ M μ _ π hp h ν
  haveI := (occupancy_laws M μ π hp h).2.1
  have hx : ν.map Prod.fst = pairLaw M μ π h :=
    Measure.fst_compProd (pairLaw M μ π h) (M.P h)
  refine ⟨hx,?_,?_⟩
  · rw [stateLaw]
    exact Measure.snd_compProd (pairLaw M μ π h) (M.P h)
  · change ν.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hx,pair_marginal M μ π h (hp h)]

end BanditRLProof.RL.BellmanRank

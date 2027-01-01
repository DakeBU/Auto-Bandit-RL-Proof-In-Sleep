import BanditRLProof.RL.PolicyRate
import BanditRLProof.RL.MeasuredSelection

/-!
Agarwal et al., June 27, 2026. Theorem 8.6, pp. 100 and 104–107. On a supplied run with
correct conditional batches obtain the performance guarantee on one measurable event.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- The uniform rate, compatible tolerance, conditional product law, measurable batch tests and almost sure maximizing choices on nonempty sets. -/
def sampledRun {G Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace Z] (P : Measure Ω) (H T m : ℕ) (δ ε : ℝ)
    (rate : ℕ → ℝ → ℝ) (L : ℕ → G → Z → ℝ) (ν : ℕ → G → Measure Z)
    (E : ℕ → G → G → ℝ) (u : G → ℝ) (past : ℕ → Ω → Y) (pick : ℕ → Y → G)
    (D : ℕ → ℕ → Ω → Fin m → Z) : Prop :=
  let b := rate m (δ / (T * (H:ℝ)))
  b ≤ ε ∧ uniformRate H L rate ∧
    (∀ t < T, ∀ h < H, freshBatch P (past t) (D t h) (fun y => ν h (pick t y))) ∧
    (∀ t < T, ∀ h < H, MeasurableSet (batchEvent m (L h) (fun y => E h (pick t y)) b)) ∧
    ∀ᵐ ω ∂P, followsChoices H T ε u
      (fun t h g => batchMean (L h g) (D t h ω)) (fun t => pick t (past t ω))

theorem elimination_run :
  ∀ {G S A Ω Y Z : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace Z] (useV : Bool) (M : Model S A) (s : S) (H d m : ℕ) (B C δ ε : ℝ)
    (q : G → ℕ → S × A → ℝ) (π : G → ℕ → S → A) (z : G)
    (hc : ∀ g, consistent H (q g) (π g)) (P : Measure Ω) [IsProbabilityMeasure P]
    (rate : ℕ → ℝ → ℝ) (past : ℕ → Ω → Y) (pick : ℕ → Y → G)
    (L : ℕ → G → Z → ℝ) (ν : ℕ → G → Measure Z) (D : ℕ → ℕ → Ω → Fin m → Z),
    0 < H → 0 < d → 0 < m → 0 < δ → δ < 1 → 0 < ε → realizes M H (q z) →
    let T := rankRounds H d B C ε
    let E := modeError useV M s H q π
    budgeted H d B C E →
    modeRank useV M s H d q π → populationMeans H L ν E →
    sampledRun P H T m δ ε rate L ν E (fun g => predicted H (q g) 0 s) past pick D →
    let f := fun (ω : Ω) t => pick t (past t ω)
    let e := fun (ω : Ω) t h g => batchMean (L h g) (D t h ω)
    ∃ U : Set Ω, MeasurableSet U ∧ ENNReal.ofReal (1-δ) ≤ P U ∧
      ∀ ω ∈ U, recommendedValue M s H T q π hc (e ω) (f ω)
        (9 * (ε * Real.sqrt ((d:ℝ) * (H:ℝ)^3 * rankLog H d B C ε))) := by
  intro G S A Ω Y Z _ _ _ _ _ _ v M s H d m B C δ ε q π z hc P _ rate past pick L ν D
    hh hd hm hp hp' he hz T E hf hr hμ hrun f e
  obtain ⟨hb,hu,hfresh,hmeas,hchoice⟩ := hrun
  have ht : 0 < T := (rank_rounds H d B C ε hh hd hf.1 hf.2.1 he).1
  obtain ⟨_,hmU,hprob⟩ := uniform_batches P H T m δ L ν E rate past pick D hh ht hm hp hp'
    hu hμ hfresh hmeas
  obtain ⟨V,hV,hprob',hsub,hch⟩ := measured_selection P _ _ hmU hchoice
  refine ⟨V,hV,hprob.trans hprob'.symm.le,?_⟩
  intro ω hω
  exact policy_rate v M s H d B C _ ε q π (f ω) (e ω) z hc hh hd he hb hz hr hf
    (hsub hω) (hch ω hω)

end BanditRLProof.RL.BellmanRank

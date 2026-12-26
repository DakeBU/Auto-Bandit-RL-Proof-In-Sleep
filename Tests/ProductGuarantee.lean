import BanditRLProof.RL.ProductGuarantee

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
open BanditRLProof.RL.UniformLoss
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.ProductGuaranteeCanary

theorem certain_path {S A Y : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    [MeasurableSpace Y] {d : ℕ}
    (M : Model S A) (x : S) (H m : ℕ) (φ : S × A → EuclideanSpace ℝ (Fin d)) (W δ α : ℝ)
    (U : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    0 < H → 0 < d → 0 ≤ W → 0 < δ → δ < 1 → 0 < α →
    Measurable φ → (∀ y, ‖φ y‖ ≤ 1) → boundedBackups M H φ W U →
    let G := Fin H → ↥(weights (fun s a => φ (s,a)) W H)
    let q := productScore H φ W
    let C := max 1 (2*W)
    let ε := targetTolerance H d 1 C α
    let T := rankRounds H d 1 C ε
    let p := δ / (T * (H:ℝ))
    linearBatch H d W ε p ≤ m →
    ∀ (π : G → ℕ → S → A) (hc : ∀ g, consistent H (q g) (π g))
      (P : Measure Unit) [IsProbabilityMeasure P] (past : ℕ → Unit → Y)
      (pick : ℕ → Y → G) (D : ℕ → ℕ → Unit → Fin m → (S × A) × S),
    let E := modeError false M x H q π
    let L := scoreFamily M H q
    let ν := fun h i => observationLaw M (Measure.dirac x) h (π i) (π i)
    (∀ t < T, ∀ h < H, freshBatch P (past t) (D t h) (fun y => ν h (pick t y))) →
    (∀ t < T, ∀ h < H, MeasurableSet
      (batchEvent m (L h) (fun y => E h (pick t y)) (qRadius d m W H p))) →
    let f := fun (ω : Unit) t => pick t (past t ω)
    let e := fun (ω : Unit) t h g => batchMean (L h g) (D t h ω)
    (∀ᵐ ω ∂P, followsChoices H T ε (fun g => predicted H (q g) 0 x) (e ω) (f ω)) →
    recommendedValue M x H T q π hc (e ()) (f ()) α := by
  intro hh hd hw hp hp' ha hm hf hb G q C ε T p hsize π hc P _ past pick D E L ν
    hfresh hmeas f e hchoice
  obtain ⟨V,_,hV,hu⟩ := product_guarantee M x H m φ W δ α U hh hd hw hp hp' ha hm hf hb
    hsize π hc P past pick D hfresh hmeas hchoice
  have hpos := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp')).trans_le hV
  obtain ⟨ω,hω⟩ := nonempty_of_measure_ne_zero hpos.ne'
  exact hu ω hω

theorem equal_estimates {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] {d : ℕ} (M : Model S A) (x : S) (H T : ℕ)
    (φ : S × A → EuclideanSpace ℝ (Fin d)) (W α : ℝ) :
    let G := Fin H → ↥(weights (fun s a => φ (s,a)) W H)
    let q := productScore H φ W
    ∀ (π : G → ℕ → S → A) (hc : ∀ g, consistent H (q g) (π g))
      (e : ℕ → ℕ → G → ℝ) (f : ℕ → G),
    recommendedValue M x H T q π hc e f α →
    (∀ i < T, selfEstimate H e f i = selfEstimate H e f 0) →
    ∀ j < T, envelope (atStage M H 0) x - returnAt M H (π (f j)) (hc (f j)).1 0 x ≤ α := by
  intro G q π hc e f h ht j hj
  exact h.2 j ⟨hj,fun i hi => ((ht j hj).trans (ht i hi).symm).le⟩

end Tests.ProductGuaranteeCanary

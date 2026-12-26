import BanditRLProof.RL.SharedObservations
import BanditRLProof.RL.ProductGuarantee

/-!
Agarwal et al., June 27, 2026. After Corollary 8.8, p. 101. Shared Q episodes.
The Q guarantee for linear products applies to shared full episodes with
the specified conditional law.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
open BanditRLProof.RL.UniformLoss
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem episode_guarantee :
  ∀ {S A Ω Y : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    [MeasurableSpace Ω] [MeasurableSpace Y] {d : ℕ}
    (M : Model S A) (x : S) (H m : ℕ) (φ : S × A → EuclideanSpace ℝ (Fin d)) (W δ α : ℝ)
    (U : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
    ∀ (hh : 0 < H), 0 < d → 0 ≤ W → 0 < δ → δ < 1 → 0 < α →
    Measurable φ → (∀ y, ‖φ y‖ ≤ 1) → boundedBackups M H φ W U →
    let G := Fin H → ↥(weights (fun s a => φ (s,a)) W H)
    let q := productScore H φ W
    let C := max 1 (2*W)
    let ε := targetTolerance H d 1 C α
    let T := rankRounds H d 1 C ε
    let p := δ / (T * (H:ℝ))
    linearBatch H d W ε p ≤ m →
    ∀ (π : G → ℕ → S → A) (hc : ∀ g, consistent H (q g) (π g))
      (P : Measure Ω) [IsProbabilityMeasure P] (past : ℕ → Ω → Y)
      (pick : ℕ → Y → G) (D : ℕ → Ω → Fin m → Fin H → (S × A) × S),
    let E := modeError false M x H q π
    let L := scoreFamily M H q
    (∀ t < T, freshBatch P (past t) (D t) (fun y =>
      episodeLaw M (Measure.dirac x) H (π (pick t y)) (hc (pick t y)).1)) →
    (∀ t < T, ∀ h < H, MeasurableSet
      (batchEvent m (L h) (fun y => E h (pick t y)) (qRadius d m W H p))) →
    let f := fun (ω : Ω) t => pick t (past t ω)
    let e := fun (ω : Ω) t h g => batchMean (L h g) (readBatch hh (D t) h ω)
    (∀ᵐ ω ∂P, followsChoices H T ε (fun g => predicted H (q g) 0 x) (e ω) (f ω)) →
    ∃ V : Set Ω, MeasurableSet V ∧ ENNReal.ofReal (1-δ) ≤ P V ∧
      ∀ ω ∈ V, recommendedValue M x H T q π hc (e ω) (f ω) α := by
  intro S A Ω Y _ _ _ _ _ d M x H m φ W δ α U hh hd hw hδ hδ' ha hm hf hb
    G q C ε T p hsize π hc P _ past pick D E L hs hmeas f e hchoice
  have ht (t : ℕ) (i : t < T) := shared_observations M (Measure.dirac x) hh P (past t)
    (D t) (fun y => π (pick t y)) (fun y => (hc (pick t y)).1) (hs t i)
  exact product_guarantee M x H m φ W δ α U hh hd hw hδ hδ' ha hm hf hb hsize π hc P
    past pick (fun t => readBatch hh (D t)) ht hmeas hchoice

end BanditRLProof.RL.BellmanRank

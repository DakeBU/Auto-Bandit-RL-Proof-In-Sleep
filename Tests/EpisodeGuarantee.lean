import BanditRLProof.RL.EpisodeGuarantee

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
open BanditRLProof.RL.UniformLoss
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.EpisodeGuaranteeCanary

theorem certain_path {S A Y : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    [MeasurableSpace Y] {d : ℕ}
    (M : Model S A) (x : S) (H m : ℕ) (φ : S × A → EuclideanSpace ℝ (Fin d)) (W δ α : ℝ)
    (U : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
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
      (P : Measure Unit) [IsProbabilityMeasure P] (past : ℕ → Unit → Y)
      (pick : ℕ → Y → G) (D : ℕ → Unit → Fin m → Fin H → (S × A) × S),
    let E := modeError false M x H q π
    let L := scoreFamily M H q
    (∀ t < T, freshBatch P (past t) (D t) (fun y =>
      episodeLaw M (Measure.dirac x) H (π (pick t y)) (hc (pick t y)).1)) →
    (∀ t < T, ∀ h < H, MeasurableSet
      (batchEvent m (L h) (fun y => E h (pick t y)) (qRadius d m W H p))) →
    let f := fun (ω : Unit) t => pick t (past t ω)
    let e := fun (ω : Unit) t h g => batchMean (L h g) (readBatch hh (D t) h ω)
    (∀ᵐ ω ∂P, followsChoices H T ε (fun g => predicted H (q g) 0 x) (e ω) (f ω)) →
    recommendedValue M x H T q π hc (e ()) (f ()) α := by
  intro hh hd hw hδ hδ' ha hm hf hb G q C ε T p hsize π hc P _ past pick D E L hs
    hmeas f e hchoice
  obtain ⟨V,_,hV,hu⟩ := episode_guarantee M x H m φ W δ α U hh hd hw hδ hδ' ha hm hf hb
    hsize π hc P past pick D hs hmeas hchoice
  have hpos := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hδ')).trans_le hV
  obtain ⟨ω,hω⟩ := nonempty_of_measure_ne_zero hpos.ne'
  exact hu ω hω

theorem shared_successors {S A : Type*} (x y z : S) (a b : A) :
    let D := fun (_ : Unit) (_ : Fin 1) (h : Fin 2) =>
      if h.val = 0 then ((x,a),y) else ((y,b),z)
    (readBatch (by decide) D 0 () 0).2 = (readBatch (by decide) D 1 () 0).1.1 ∧
      (readBatch (by decide) D 1 () 0).2 = z := by
  intro D
  exact ⟨rfl,rfl⟩

end Tests.EpisodeGuaranteeCanary

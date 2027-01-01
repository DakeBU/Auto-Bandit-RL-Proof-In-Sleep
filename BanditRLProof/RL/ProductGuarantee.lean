import BanditRLProof.RL.ProductInputs
import BanditRLProof.RL.LinearSchedule
import BanditRLProof.RL.ActionGuarantee

/-!
Agarwal et al., June 27, 2026. Corollary 8.8, p. 101.
With the sufficient schedule, every tied empirical recommendation has the
requested accuracy on a common event.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
open BanditRLProof.RL.UniformLoss
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem product_guarantee :
  ∀ {S A Ω Y : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    [MeasurableSpace Ω] [MeasurableSpace Y] {d : ℕ}
    (M : Model S A) (x : S) (H m : ℕ) (φ : S × A → EuclideanSpace ℝ (Fin d)) (W δ α : ℝ)
    (U : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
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
      (P : Measure Ω) [IsProbabilityMeasure P] (past : ℕ → Ω → Y)
      (pick : ℕ → Y → G) (D : ℕ → ℕ → Ω → Fin m → (S × A) × S),
    let E := modeError false M x H q π
    let L := scoreFamily M H q
    let ν := fun h i => observationLaw M (Measure.dirac x) h (π i) (π i)
    (∀ t < T, ∀ h < H, freshBatch P (past t) (D t h) (fun y => ν h (pick t y))) →
    (∀ t < T, ∀ h < H, MeasurableSet
      (batchEvent m (L h) (fun y => E h (pick t y)) (qRadius d m W H p))) →
    let f := fun (ω : Ω) t => pick t (past t ω)
    let e := fun (ω : Ω) t h g => batchMean (L h g) (D t h ω)
    (∀ᵐ ω ∂P, followsChoices H T ε (fun g => predicted H (q g) 0 x) (e ω) (f ω)) →
    ∃ V : Set Ω, MeasurableSet V ∧ ENNReal.ofReal (1-δ) ≤ P V ∧
      ∀ ω ∈ V, recommendedValue M x H T q π hc (e ω) (f ω) α := by
  intro S A Ω Y _ _ _ _ _ d M x H m φ W δ α U hh hd hw hp hp' ha hm hf hb
    G q C ε T p hsize π hc P _ past pick D E L ν hfresh hmeas f e hchoice
  obtain ⟨⟨z,hz⟩,hfac,huniform⟩ := product_inputs M x H φ W U π hw hm hf hb hc
  obtain ⟨he,_,_,_,hm',hr,hbnd,_⟩ := linear_schedule H d m W δ α hh hd hw hp hp' ha hsize
  let rate := fun n t => qRadius d n W H t
  have hrun : sampledRun P H T m δ ε rate L ν E (fun g => predicted H (q g) 0 x)
      past pick D := ⟨hr,huniform,hfresh,hmeas,hchoice⟩
  obtain ⟨V,hV,hprob,hgood⟩ := action_guarantee M x H d m 1 C δ ε q π z hc P rate past pick D
    hh hd hm' hp hp' he hz hfac hrun
  refine ⟨V,hV,hprob,fun ω hω => ⟨(hgood ω hω).1,?_⟩⟩
  exact fun t ht => ((hgood ω hω).2 t ht).trans hbnd

end BanditRLProof.RL.BellmanRank

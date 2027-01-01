import BanditRLProof.RL.CoveredRate
import BanditRLProof.RL.SupportSchedule
import BanditRLProof.RL.ValueGuarantee

/-!
Agarwal et al., June 27, 2026. Corollary 8.13, p. 104. Apply the V guarantee to a finite
cover with the actual importance-weighted rate supplied on each group.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem support_guarantee :
  ∀ {G I S A Ω Y : Type*} [Fintype I] [Nonempty I] [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    [MeasurableSingletonClass A] [Fintype A] [MeasurableSpace Ω] [MeasurableSpace Y]
    (U : I → Set G)
    (M : Model S A) (x : S) (H d m : ℕ) (B C K W δ α J : ℝ)
    (q : G → ℕ → S × A → ℝ) (π : G → ℕ → S → A) (z : G)
    (hc : ∀ g, consistent H (q g) (π g)) (P : Measure Ω) [IsProbabilityMeasure P]
    (past : ℕ → Ω → Y) (pick : ℕ → Y → G)
    (D : ℕ → ℕ → Ω → Fin m → (S × A) × S),
    0 < H → 0 < d → 0 ≤ K → 0 ≤ W → 0 < δ → δ < 1 → 0 < α →
    Real.log (Fintype.card I : ℝ) ≤ J →
    (∀ g, ∃ i, g ∈ U i) → realizes M H (q z) →
    let L := weightedFamily M H q π
    let r := supportRadius K W (Fintype.card A) d
    (∀ i, uniformRate H (fun h (g : ↥(U i)) => L h g.val) r) →
    let ε := targetTolerance H d B C α
    let T := rankRounds H d B C ε
    supportBatch K W (Fintype.card A) d ε
      (J + Real.log (T*(H:ℝ)/δ)) ≤ m →
    let E := modeError true M x H q π
    budgeted H d B C E →
    let ν := fun h i => explorationLaw M (Measure.dirac x) h (π i)
    let b := r m (δ / (T * (H:ℝ)) / Fintype.card I)
    (∀ t < T, ∀ h < H, freshBatch P (past t) (D t h) (fun y => ν h (pick t y))) →
    (∀ t < T, ∀ h < H, MeasurableSet (batchEvent m (L h) (fun y => E h (pick t y)) b)) →
    let f := fun (ω : Ω) t => pick t (past t ω)
    let e := fun (ω : Ω) t h g => batchMean (L h g) (D t h ω)
    (∀ᵐ ω ∂P, followsChoices H T ε (fun g => predicted H (q g) 0 x) (e ω) (f ω)) →
    ∃ V : Set Ω, MeasurableSet V ∧ ENNReal.ofReal (1-δ) ≤ P V ∧
      ∀ ω ∈ V, recommendedValue M x H T q π hc (e ω) (f ω) α := by
  intro G I S A Ω Y _ _ _ _ _ _ _ _ _ U M x H d m B C K W δ α J q π z hc P _ past pick D
    hh hd hk hw hp hp' ha hj hcover hz L r hlocal ε T hm E hf ν b hfresh hmeas f e hchoice
  let rate := fun m p => r m (p / Fintype.card I)
  have hu : uniformRate H L rate := covered_rate H L U r hcover hlocal
  obtain ⟨he,_,hm',hr,hb⟩ := support_schedule H d (Fintype.card I) m (Fintype.card A)
    B C K W δ α J hh hd Fintype.card_pos Fintype.card_pos hf.1 hf.2.1 hk hw hp hp' ha hj hm
  have hrun : sampledRun P H T m δ ε rate L ν E (fun g => predicted H (q g) 0 x)
      past pick D := ⟨hr,hu,hfresh,hmeas,hchoice⟩
  obtain ⟨V,hV,hpV,hv⟩ := value_guarantee M x H d m B C δ ε q π z hc P rate past pick D
    hh hd hm' hp hp' he hz hf hrun
  refine ⟨V,hV,hpV,fun ω hω => ⟨(hv ω hω).1,?_⟩⟩
  exact fun t ht => ((hv ω hω).2 t ht).trans hb

end BanditRLProof.RL.BellmanRank

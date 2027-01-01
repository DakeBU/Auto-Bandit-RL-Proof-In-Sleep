import BanditRLProof.OnlineValidationIndex

/-!
Francesco Orabona, arXiv 1912.13213v10, the application after Theorem 3.17, printed pp. 31–32, PDF pp. 43–44.
Protect every empirical tie on the independent validation block. The success event is jointly measurable. For fixed training the original theorem on a finite list applies.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineTraining BanditRL.OnlineSampling

noncomputable section
namespace BanditRL.OnlineRisk

def validationSuccess {Ω I D V : Type*} [MeasurableSpace D]
    (ρ : Measure D) (f : V → D → ℝ) (X : I → Ω → V) (T : ℕ) (ε : ℝ) : Set (Ω × (Fin T → D)) :=
  {p | ∀ i, (∀ j, sampleRisk f p.2 (X i p.1) ≤ sampleRisk f p.2 (X j p.1)) →
    ∀ j, population ρ f (X i p.1) ≤ population ρ f (X j p.1) + ε}

theorem measurable_validation_success {Ω I D V : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [MeasurableSpace V] [Fintype I]
    (ρ : Measure D) [IsProbabilityMeasure ρ] (f : V → D → ℝ) (hf : Measurable (Function.uncurry f))
    (X : I → Ω → V) (hx : ∀ i, Measurable (X i)) (T : ℕ) (ε : ℝ) :
    MeasurableSet (validationSuccess ρ f X T ε) := by
  have hL : Measurable (population ρ f) := hf.stronglyMeasurable.integral_prod_right.measurable
  have hm := measurable_validation_score f hf X hx T
  have hr (i) : Measurable (fun p : Ω × (Fin T → D) => population ρ f (X i p.1)) :=
    hL.comp ((hx i).comp measurable_fst)
  unfold validationSuccess
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro i
  have neg (q : Ω × (Fin T → D) → Prop) : {p | ¬q p} = {p | q p}ᶜ := rfl
  simp only [imp_iff_not_or, Set.setOf_or, neg, Set.setOf_forall]
  exact (MeasurableSet.iInter fun j => measurableSet_le (hm i) (hm j)).compl.union
    (MeasurableSet.iInter fun j => measurableSet_le (hr i) ((hr j).add_const ε))

theorem validation_success_slice {Ω I D V : Type*} [MeasurableSpace D] [Fintype I] [Nonempty I]
    (ρ : Measure D) [IsProbabilityMeasure ρ] (f : V → D → ℝ) (hf : ∀ v, Measurable (f v))
    (hb : ∀ v z, f v z ∈ Set.Icc (0:ℝ) 1)
    (X : I → Ω → V) (T : ℕ) (ht : 0 < T) (δ : ℝ) (hd : 0 < δ) (hlt : δ < 1)
    (ω : Ω) :
    1 - δ ≤ (Measure.pi (fun _ : Fin T => ρ)).real {z | (ω,z) ∈ validationSuccess ρ f X T (2 * Real.sqrt (2 * Real.log (2 * Fintype.card I / δ) / T))} := by
  let g : I → D → ℝ := fun i => f (X i ω)
  obtain ⟨E,_,hE,hwin⟩ := validation_product ρ g (fun i => hf _) (fun i => hb _)
    T ht univ univ_nonempty δ hd hlt
  refine hE.trans (measureReal_mono ?_)
  intro z hz i hi j
  have h := (hwin z hz i (mem_univ i) (fun k _ => hi k)).trans
    (add_le_add_left (Finset.inf'_le (population ρ g) (mem_univ j)) _)
  simpa only [card_univ] using h

end BanditRL.OnlineRisk

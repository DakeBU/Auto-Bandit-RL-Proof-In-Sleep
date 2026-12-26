import BanditRLProof.RL.ConditionalAlignment

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, p. 117.
First display of the proof of Lemma 9.9. A finite noise cap gives a square integrable direction. Under conditional unbiasedness this also controls its raw second moment.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal

noncomputable section
namespace BanditRLProof.PolicyGradient

theorem oracle_square {Ω : Type*} [mΩ : MeasurableSpace Ω] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (v g : Ω → E)
    (hv : StronglyMeasurable[m] v) (hs : MemLp v 2 μ)
    (hg : AEStronglyMeasurable[mΩ] g μ) (σ : ℝ)
    (hb : noiseBound (mΩ := mΩ) μ m (fun w => g w - v w) σ) :
    MemLp g 2 μ := by
  letI : MeasurableSpace Ω := mΩ
  have he := (noise_square μ m hm _ (hg.sub (hv.mono hm).aestronglyMeasurable) σ hb).1
  have h : MemLp (g - v) 2 μ := he
  simpa only [sub_add_cancel] using h.add hs

theorem conditional_oracle {Ω : Type*} [mΩ : MeasurableSpace Ω] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (v g : Ω → E)
    (hv : StronglyMeasurable[m] v) (hs : MemLp v 2 μ)
    (hg : AEStronglyMeasurable[mΩ] g μ) (σ : ℝ)
    (hb : noiseBound (mΩ := mΩ) μ m (fun w => g w - v w) σ)
    (hu : μ[g | m] =ᵐ[μ] v) :
    MemLp g 2 μ ∧
      (μ[fun w => inner ℝ (v w) (g w) | m] =ᵐ[μ] fun w => ‖v w‖^2) ∧
      (μ[fun w => ‖g w‖^2 | m] ≤ᵐ[μ] fun w => ‖v w‖^2 + σ^2) := by
  letI : MeasurableSpace Ω := mΩ
  have hg2 := oracle_square μ m hm v g hv hs hg σ hb
  have he := (noise_square μ m hm _ (hg.sub hs.1) σ hb).2
  refine ⟨hg2,conditional_alignment μ m hm v g hv hs hg2 hu,?_⟩
  filter_upwards [conditional_second_moment μ m hm v g hv hs hg2 hu,he] with w hw h
  exact hw.le.trans (add_le_add_right h _)

theorem oracle_energy {Ω : Type*} [mΩ : MeasurableSpace Ω] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (v g : Ω → E)
    (hv : StronglyMeasurable[m] v) (hs : MemLp v 2 μ)
    (hg : AEStronglyMeasurable[mΩ] g μ) (σ : ℝ)
    (hb : noiseBound (mΩ := mΩ) μ m (fun w => g w - v w) σ)
    (hu : μ[g | m] =ᵐ[μ] v) :
    (∫ w, ‖g w‖^2 ∂μ) ≤ (∫ w, ‖v w‖^2 ∂μ) + σ^2 := by
  letI : MeasurableSpace Ω := mΩ
  have hg2 := oracle_square μ m hm v g hv hs hg σ hb
  rw [mean_square_split μ m hm v g hv hs hg2 hu]
  exact add_le_add_right (noise_energy μ m hm _ (hg.sub hs.1) σ hb) _

end BanditRLProof.PolicyGradient

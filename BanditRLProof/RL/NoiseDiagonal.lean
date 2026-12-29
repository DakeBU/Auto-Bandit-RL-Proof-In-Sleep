import BanditRLProof.RL.InternalCover
import BanditRLProof.OFULFiniteActionOptimism
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
Agarwal et al., June 27, 2026. A counterexample to the pairwise almost-sure reading of (A.2) in Lemma A.16,
pp. 194–195. The simultaneous claim needs a common event or another uniformity argument.
-/

open MeasureTheory ProbabilityTheory Set Metric Matrix BanditRLProof.OFUL
open scoped NNReal ENNReal

noncomputable section

namespace BanditRLProof.RL.UniformNoise

/-- A single exceptional outcome determined by the value of the function at the unique state. -/
def spike (f : BoundedContinuousFunction Unit ℝ) (w : ℝ) : ℝ :=
  if w = 16 * f () then 1 else 0

theorem spike_null (f : BoundedContinuousFunction Unit ℝ) :
    spike f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 := by
  apply ae_iff.mpr
  apply measure_mono_null _ (measure_singleton (16 * f ()))
  intro w hw
  by_contra he
  have hn : w ≠ 16 * f () := he
  exact hw (by simp [spike,hn])

theorem diagonal_excess :
    Real.sqrt (2 * Real.log (Real.sqrt 65 / Real.sqrt 1 * 1 / (1/2))) +
      2 * (1/16) * Real.sqrt 64 < Real.sqrt (64 * ((65:ℝ)⁻¹ * 64)) := by
  have hu : Real.sqrt 65 ≤ 9 := Real.sqrt_le_iff.mpr (by norm_num)
  have hv := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt 65 / Real.sqrt 1 * 1 / (1/2)
    by positivity)
  have hl : Real.sqrt (2 * Real.log (Real.sqrt 65 / Real.sqrt 1 * 1 / (1/2))) ≤ 6 := by
    apply Real.sqrt_le_iff.mpr
    rw [Real.sqrt_one] at *
    constructor <;> linarith only [hu,hv]
  have h8 : Real.sqrt 64 = 8 := by
    rw [show (64 : ℝ) = 8^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have h7 : 7 < Real.sqrt (64 * ((65:ℝ)⁻¹ * 64)) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  rw [h8]
  linarith only [h7,hl]

theorem diagonal_failure :
  let μ : Measure ℝ := volume.restrict (Icc 0 1)
  let F : Filtration ℕ (inferInstance : MeasurableSpace ℝ) := ⊤
  let C : Set (BoundedContinuousFunction Unit ℝ) := {f | f () ∈ Icc 0 (1/16)}
  let N : Finset (BoundedContinuousFunction Unit ℝ) := {0}
  let x : ℕ → ℝ → Fin 1 → ℝ := fun _ _ _ => 1
  IsProbabilityMeasure μ ∧ N.card = 1 ∧ (N : Set _) ⊆ C ∧ IsCover (1/16) C (N : Set _) ∧
  (∀ f ∈ C, ∀ s, f s ∈ Icc 0 1) ∧
  (∀ t j, StronglyMeasurable[F t] (fun w => x t w j)) ∧
  (∀ t w, euclideanLength (x t w) ≤ 1) ∧
  (∀ f ∈ C, ∀ t : ℕ, StronglyMeasurable[F (t+1)] (spike f) ∧
    (μ[spike f | F t] =ᵐ[μ] 0) ∧ ∀ w, |spike f w| ≤ 1) ∧
  (∀ f ∈ C, ∀ g ∈ C, ∀ᵐ w ∂μ, |spike f w - spike g w| ≤ 2 * dist f g) ∧
  μ {w | ∀ f ∈ C,
    let V := Matrix.scalar (Fin 1) (1:ℝ)
    let M := V + finiteHorizonFeatureGram x 64 w
    let y := finiteHorizonNoiseScore x (fun _ => spike f) 64 w
    matrixNorm M⁻¹ y ≤ Real.sqrt (2 * Real.log
      (Real.sqrt M.det / Real.sqrt V.det * N.card / (1/2))) + 2 * (1/16) * Real.sqrt 64} = 0 := by
  intro μ F C N x
  refine ⟨⟨by simp [μ,Real.volume_Icc]⟩,by simp [N],?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [N,C]
  · rw [(Covering.internal_cover C _).1]
    intro f hf
    refine ⟨0,by simp [N],?_⟩
    apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
    intro s
    change f () ∈ Icc 0 (1/16) at hf
    change dist (f ()) (0:ℝ) ≤ _
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hf.1]
    simpa using hf.2
  · intro f hf s
    change f () ∈ Icc 0 (1/16) at hf
    exact ⟨hf.1,hf.2.trans (by norm_num)⟩
  · exact fun _ _ => stronglyMeasurable_const
  · intro t w
    simp [x,euclideanLength,dotProduct]
  · intro f _ t
    refine ⟨?_,?_,?_⟩
    · change StronglyMeasurable (spike f)
      unfold spike
      exact (Measurable.ite (measurableSet_singleton _) measurable_const measurable_const).stronglyMeasurable
    · exact (condExp_congr_ae (m := F t) (spike_null f)).trans (by rw [condExp_zero])
    · intro w
      unfold spike
      split <;> norm_num
  · intro f _ g _
    filter_upwards [spike_null f,spike_null g] with w hf hg
    rw [hf,hg,Pi.zero_apply,sub_zero,abs_zero]
    positivity
  · refine measure_mono_null (t := (Icc (0:ℝ) 1)ᶜ) ?_ ?_
    · intro w hw hw'
      let f := BoundedContinuousFunction.const Unit (w/16)
      have hf : f ∈ C := by
        change w / 16 ∈ Icc 0 (1/16)
        constructor <;> linarith only [hw'.1,hw'.2]
      have hsp : spike f w = 1 := if_pos (by change w = 16 * (w/16); ring)
      have h := hw f hf
      change matrixNorm _ _ ≤ _ at h
      apply (not_le.mpr diagonal_excess)
      norm_num [matrixNorm,Matrix.inv_subsingleton,Matrix.det_fin_one,Matrix.scalar_apply,
        Matrix.mulVec,dotProduct,finiteHorizonFeatureGram,prefixFeatureGram,
        finiteHorizonNoiseScore,x,hsp,N,Ring.inverse_eq_inv] at h ⊢
      exact h
    · rw [Measure.restrict_apply measurableSet_Icc.compl,compl_inter_self,measure_empty]

end BanditRLProof.RL.UniformNoise

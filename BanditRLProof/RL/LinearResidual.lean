import BanditRLProof.RL.ClosedFamily
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Process.Filtration
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Agarwal et al., June 27, 2026. Corollary A.17, pp. 195–196. The separate conditional mean identities
in (A.3) imply a common probability-one comparison for every residual pair and time.
-/

open MeasureTheory Set Matrix

noncomputable section

namespace BanditRLProof.RL.StageConfidence

theorem conditional_distance {Ω : Type*} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {m' : MeasurableSpace Ω} (hm : m' ≤ m)
    (X Y : Ω → ℝ) (hX : Integrable X μ) (hY : Integrable Y μ) (r : ℝ)
    (h : ∀ w, |X w - Y w| ≤ r) :
    ∀ᵐ w ∂μ, |(μ[X | m']) w - (μ[Y | m']) w| ≤ r := by
  have hu := condExp_mono (m := m') (hX.sub hY) (integrable_const (μ := μ) r)
    (Filter.Eventually.of_forall fun w => (abs_le.mp (h w)).2)
  have hl := condExp_mono (m := m') (integrable_const (μ := μ) (-r)) (hX.sub hY)
    (Filter.Eventually.of_forall fun w => (abs_le.mp (h w)).1)
  rw [condExp_const hm] at hu hl
  filter_upwards [hu,hl,condExp_sub hX hY m'] with w hw hv he
  rw [← Pi.sub_apply,← he]
  exact abs_le.mpr ⟨hv,hw⟩

theorem residual_control :
  ∀ {Ω S : Type*} [m : MeasurableSpace Ω] [TopologicalSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ} (F : Filtration ℕ m)
    (x : ℕ → Ω → Fin d → ℝ) (y : ℕ → Ω → S)
    (C : Set (BoundedContinuousFunction S ℝ))
    (u : BoundedContinuousFunction S ℝ → Fin d → ℝ) (H : ℝ),
    0 ≤ H → (∀ f ∈ C, ∀ s, f s ∈ Icc 0 H) →
    (∀ i j, StronglyMeasurable[F i] (fun w => x i w j)) →
    (∀ f ∈ C, ∀ i, StronglyMeasurable[F (i+1)] (fun w => f (y i w))) →
    (∀ f ∈ C, ∀ i, μ[fun w => f (y i w) | F i] =ᵐ[μ] fun w => u f ⬝ᵥ x i w) →
    let e := fun f : BoundedContinuousFunction S ℝ => fun i w => f (y i w) - u f ⬝ᵥ x i w
    (∀ f ∈ C, ∀ i, StronglyMeasurable[F (i+1)] (e f i) ∧
      (μ[e f i | F i] =ᵐ[μ] 0) ∧ ∀ᵐ w ∂μ, |e f i w| ≤ H) ∧
    (∀ᵐ w ∂μ, ∀ f ∈ C, ∀ g ∈ C, ∀ i, |e f i w - e g i w| ≤ 2 * dist f g) := by
  intro Ω S m top μ prob d F x y C u H hH hr hx hy hc e
  let Z := fun f : BoundedContinuousFunction S ℝ => fun i w => f (y i w)
  have hint (f) (hf : f ∈ C) (i) : Integrable (Z f i) μ := by
    apply Integrable.of_bound ((hy f hf i).mono (F.le _)).aestronglyMeasurable H
    exact Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hr f hf _).1]
      exact (hr f hf _).2
  have hd (f g : BoundedContinuousFunction S ℝ) i w :
      |Z f i w - Z g i w| ≤ dist f g := by
    rw [← Real.dist_eq]
    exact BoundedContinuousFunction.dist_coe_le_dist _
  constructor
  · intro f hf i
    let U := fun w => u f ⬝ᵥ x i w
    have hm : StronglyMeasurable[F i] U := by
      have hU : U = ∑ j, (fun w => u f j * x i w j) := by
        ext w
        rw [Finset.sum_apply]
        rfl
      rw [hU]
      exact Finset.stronglyMeasurable_sum Finset.univ fun j _ => (hx i j).const_mul (u f j)
    have he : μ[Z f i | F i] =ᵐ[μ] U := hc f hf i
    have hi : Integrable U μ := integrable_condExp.congr he
    refine ⟨(hy f hf i).sub (hm.mono (F.mono (Nat.le_succ i))),?_,?_⟩
    · change μ[Z f i - U | F i] =ᵐ[μ] 0
      have ht := condExp_sub (hint f hf i) hi (F i)
      rw [condExp_of_stronglyMeasurable (F.le i) hm hi] at ht
      filter_upwards [ht,he] with w hw hv
      rw [hw,Pi.sub_apply,hv,sub_self,Pi.zero_apply]
    · have hu := condExp_mono (m := F i) (hint f hf i) (integrable_const (μ := μ) H)
        (Filter.Eventually.of_forall fun w => (hr f hf _).2)
      rw [condExp_const (F.le i)] at hu
      have hl := condExp_nonneg (m := F i) (μ := μ) (f := Z f i)
        (Filter.Eventually.of_forall fun w => (hr f hf _).1)
      filter_upwards [hu,hl,he] with w hw hv ht
      change |Z f i w - U w| ≤ H
      rw [← ht]
      have hr' : Z f i w ∈ Icc 0 H := hr f hf _
      change (μ[Z f i | F i]) w ≤ H at hw
      change 0 ≤ (μ[Z f i | F i]) w at hv
      exact abs_le.mpr ⟨by linarith [hr'.1],by linarith [hr'.2]⟩
  · let D := fun q : ↥C × ↥C => {z : Fin d → ℝ |
      |u q.1.val ⬝ᵥ z - u q.2.val ⬝ᵥ z| ≤ dist q.1.val q.2.val}
    have hD (q) : IsClosed (D q) :=
      isClosed_le (((continuous_const.dotProduct continuous_id).sub
        (continuous_const.dotProduct continuous_id)).abs) continuous_const
    have hall : ∀ᵐ w ∂μ, ∀ i, ∀ q, x i w ∈ D q := by
      apply ae_all_iff.mpr
      intro i
      apply closed_family μ (x i) D hD
      rintro ⟨⟨f,hf⟩,⟨g,hg⟩⟩
      have hb := conditional_distance μ (F.le i) _ _ (hint f hf i) (hint g hg i)
        (dist f g) (hd f g i)
      filter_upwards [hb,hc f hf i,hc g hg i] with w hw hf' hg'
      unfold Z at hw
      rw [hf',hg'] at hw
      exact hw
    filter_upwards [hall] with w hw
    intro f hf g hg i
    have ha : |u f ⬝ᵥ x i w - u g ⬝ᵥ x i w| ≤ dist f g := hw i (⟨f,hf⟩,⟨g,hg⟩)
    change |(Z f i w - u f ⬝ᵥ x i w) - (Z g i w - u g ⬝ᵥ x i w)| ≤ 2 * dist f g
    rw [sub_sub_sub_comm,two_mul]
    exact (abs_sub _ _).trans (add_le_add (hd f g i w) ha)

end BanditRLProof.RL.StageConfidence

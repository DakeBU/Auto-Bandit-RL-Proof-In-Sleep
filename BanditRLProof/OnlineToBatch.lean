import BanditRLProof.OnlineSampleHistory
import BanditRLProof.OnlineIndependentQuery
import BanditRLProof.OnlineLinearization
import BanditRLProof.OnlineLearningRegret
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, printed pp. 24–25, PDF pp. 36–37.
Theorem 3.1 for finite expectations. The averaged prediction is feasible almost surely. The measurable risk at that point is assumed integrable.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineLearning BanditRL.OnlineConvex
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRL.OnlineToBatch

theorem population_convex {D E : Type*} [MeasurableSpace D]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ρ : Measure D) [IsProbabilityMeasure ρ]
    (V : BanditRL.OnlineGradientDescent.Domain E) (f : E → D → EReal)
    (hsub : ∀ z, BanditRL.OnlineSubgradientDescent.SubdifferentiableOn V (fun x => f x z))
    (hint : ∀ x ∈ V.carrier, Integrable (fun z => (f x z).toReal) ρ) :
    ConvexOn ℝ V.carrier (fun x => ∫ z, (f x z).toReal ∂ρ) := by
  refine ⟨V.convex, ?_⟩
  intro x hx y hy a b ha hb hab
  let q := a • x + b • y
  have hq : q ∈ V.carrier := V.convex hx hy ha hb hab
  have hbound : ∀ z, (f q z).toReal ≤ a * (f x z).toReal + b * (f y z).toReal := by
    intro z
    obtain ⟨g, hg⟩ := (hsub z).2 q hq
    have h₁ := BanditRL.OnlineLinearization.support_gap V _ (hsub z) q g x hx hg
    have h₂ := BanditRL.OnlineLinearization.support_gap V _ (hsub z) q g y hy hg
    have hzero : a * inner ℝ g (q - x) + b * inner ℝ g (q - y) = 0 := by
      rw [inner_sub_right, inner_sub_right]
      calc
        _ = (a + b) * inner ℝ g q - (a * inner ℝ g x + b * inner ℝ g y) := by ring
        _ = 0 := by
          rw [hab, one_mul]
          dsimp [q]
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, sub_self]
    have hadd := add_le_add (mul_le_mul_of_nonneg_left h₁ ha)
      (mul_le_mul_of_nonneg_left h₂ hb)
    rw [hzero] at hadd
    calc
      _ = (a + b) * (f q z).toReal := by rw [hab, one_mul]
      _ ≤ _ := by linarith
  simp only [smul_eq_mul]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((hint x hx).const_mul a) ((hint y hy).const_mul b)]
  exact integral_mono (hint q hq) (((hint x hx).const_mul a).add
    ((hint y hy).const_mul b)) hbound

theorem weighted_conversion {Ω D E : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ρ : Measure D} [IsProbabilityMeasure ρ]
    [AddCommGroup E] [Module ℝ E]
    (f : E → D → ℝ) (hf : Measurable (Function.uncurry f))
    (Z : ℕ → Ω → D) (X : ℕ → Ω → E) (α : ℕ → ℝ) (T : ℕ)
    (hz : ∀ t < T, Measurable (Z t)) (hlaw : ∀ t < T, P.map (Z t) = ρ)
    (hx : ∀ t < T, Measurable (X t)) (hind : ∀ t < T, IndepFun (X t) (Z t) P)
    (hi : ∀ t < T, Integrable (fun ω => f (X t ω) (Z t ω)) P)
    (V : Set E) (hconv : ConvexOn ℝ V (fun x => ∫ z, f x z ∂ρ))
    (hT : 0 < T) (hα : ∀ t < T, 0 < α t)
    (hplay : ∀ᵐ ω ∂P, ∀ t < T, X t ω ∈ V)
    (havg : Integrable (fun ω => ∫ z, f ((range T).centerMass α (fun t => X t ω)) z ∂ρ) P)
    (hint : ∀ x ∈ V, Integrable (f x) ρ)
    (u : E) (hu : u ∈ V) :
    (∀ᵐ ω ∂P, (range T).centerMass α (fun t => X t ω) ∈ V) ∧
    Integrable (fun ω => comparatorRegret (fun t x => α t * f x (Z t ω)) (fun t => X t ω) u T) P ∧
    (∫ ω, ∫ z, f ((range T).centerMass α (fun t => X t ω)) z ∂ρ ∂P) ≤
      (∫ z, f u z ∂ρ) + (∫ ω, comparatorRegret (fun t x => α t * f x (Z t ω)) (fun t => X t ω) u T ∂P) /
      (∑ t ∈ range T, α t) := by
  let W := ∑ t ∈ range T, α t
  have hW : 0 < W :=
    sum_pos (fun t ht => hα t (mem_range.mp ht)) ⟨0, mem_range.mpr hT⟩
  have hw : ∀ t ∈ range T, 0 ≤ α t := fun t ht => (hα t (mem_range.mp ht)).le
  have huZ : ∀ t ∈ range T,
      Integrable (fun ω => α t * f u (Z t ω)) P := by
    intro t ht
    have ht' := mem_range.mp ht
    have hiu : Integrable (f u) (P.map (Z t)) := by
      rw [hlaw t ht']
      exact hint u hu
    exact ((integrable_map_measure hiu.aestronglyMeasurable
      (hz t ht').aemeasurable).mp hiu).const_mul (α t)
  have hcomp : (∫ ω, ∑ t ∈ range T, α t * f u (Z t ω) ∂P) =
      W * ∫ z, f u z ∂ρ := by
    rw [integral_finset_sum _ huZ]
    unfold W
    rw [sum_mul]
    refine sum_congr rfl fun t ht => ?_
    have ht' := mem_range.mp ht
    rw [integral_const_mul, ← hlaw t ht', integral_map (hz t ht').aemeasurable]
    rw [hlaw t ht']
    exact (hint u hu).aestronglyMeasurable
  obtain ⟨hpop, hsamp, heq⟩ := equation_3_1 f hf Z X α T hz hlaw hx hind hi
  refine ⟨?_, hsamp.sub (integrable_finset_sum _ huZ), ?_⟩
  · filter_upwards [hplay] with ω hω
    exact hconv.1.centerMass_mem hw hW (fun t ht => hω t (mem_range.mp ht))
  calc
    _ ≤ ∫ ω, (∑ t ∈ range T, α t * ∫ z, f (X t ω) z ∂ρ) / W ∂P := by
      apply integral_mono_ae havg (hpop.div_const W)
      filter_upwards [hplay] with ω hω
      have hj := hconv.map_centerMass_le (p := fun t => X t ω) hw hW
        (fun t ht => hω t (mem_range.mp ht))
      simpa only [Finset.centerMass, Function.comp_apply, smul_eq_mul,
        div_eq_inv_mul, W] using hj
    _ = _ := by
      unfold comparatorRegret
      rw [integral_div, heq, integral_sub hsamp (integrable_finset_sum _ huZ), hcomp]
      change _ / W = _ + (_ - W * _) / W
      field_simp
      ring

theorem theorem_3_1 {Ω R D E : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
    [MeasurableSpace D] [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ρ : Measure D} [IsProbabilityMeasure ρ]
    (V : BanditRL.OnlineGradientDescent.Domain E) (f : E → D → EReal)
    (hsub : ∀ z, BanditRL.OnlineSubgradientDescent.SubdifferentiableOn V (fun x => f x z))
    (hf : Measurable (fun p : E × D => (f p.1 p.2).toReal))
    (hint : ∀ x ∈ V.carrier, Integrable (fun z => (f x z).toReal) ρ)
    {T : ℕ} (U : Ω → R) (Z : ℕ → Ω → D) (X : ℕ → Ω → E)
    (hseed_meas : Measurable U) (hz : ∀ t < T, Measurable (Z t))
    (hdraw : iIndepFun (fun i : Fin T => Z i.val) P)
    (hseed : IndepFun U (fun ω (i : Fin T) => Z i.val ω) P)
    (hpast : ∀ t < T, ∃ A : R × (Fin t → D) → E, Measurable A ∧
      ∀ ω, X t ω = A (U ω, fun j => Z j.val ω))
    (hlaw : ∀ t < T, P.map (Z t) = ρ)
    (α : ℕ → ℝ) (hT : 0 < T) (hα : ∀ t < T, 0 < α t)
    (hplay : ∀ᵐ ω ∂P, ∀ t < T, X t ω ∈ V.carrier)
    (hi : ∀ t < T, Integrable (fun ω => (f (X t ω) (Z t ω)).toReal) P)
    (havg : Integrable (fun ω => ∫ z, (f ((range T).centerMass α (fun t => X t ω)) z).toReal ∂ρ) P)
    (u : E) (hu : u ∈ V.carrier) :
    (∀ᵐ ω ∂P, (range T).centerMass α (fun t => X t ω) ∈ V.carrier) ∧
    Integrable (fun ω => comparatorRegret (fun t x => α t * (f x (Z t ω)).toReal) (fun t => X t ω) u T) P ∧
    (∫ ω, ∫ z, (f ((range T).centerMass α (fun t => X t ω)) z).toReal ∂ρ ∂P) ≤
      (∫ z, (f u z).toReal ∂ρ) +
      (∫ ω, comparatorRegret (fun t x => α t * (f x (Z t ω)).toReal) (fun t => X t ω) u T ∂P) /
      (∑ t ∈ range T, α t) := by
  have hp := fun t (ht : t < T) =>
    past_prediction_independent U Z X hseed_meas hz hdraw hseed hpast ht
  exact weighted_conversion (fun x z => (f x z).toReal) hf Z X α T hz hlaw
    (fun t ht => (hp t ht).1) (fun t ht => (hp t ht).2) hi V.carrier
    (population_convex ρ V f hsub hint) hT hα hplay havg hint u hu

end BanditRL.OnlineToBatch

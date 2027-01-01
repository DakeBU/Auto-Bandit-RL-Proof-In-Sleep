import BanditRLProof.OnlineTaylorSegment
import BanditRLProof.OnlineStrongAttainment
import BanditRLProof.OnlineDualCarrier
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Definition 4.1, Theorem 4.3 and Theorem 4.6, pp. 34–36.
Definition 4.1 with a specified comparison norm on an arbitrary convex set of finite points. Recover both earlier conventions and identify the chord statement in real coordinates.
-/

open BanditRL.OnlineBregman BanditRL.OnlineLearning.GroupNorm
open Set
noncomputable section
namespace BanditRL.OnlineConvex

def normCurvature {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E → ℝ) (f : E → EReal) (V : Set E) (μ : ℝ) : Prop :=
  normLaw p ∧ SourceProper f ∧ 0 ≤ μ ∧ V ⊆ effectiveDomain f ∧ Convex ℝ V ∧
  ∀ x ∈ V, ∀ y ∈ V, ∀ a : ℝ, 0 < a → a < 1 →
    f (a • x + (1-a) • y) ≤ (a : EReal) * f x + ((1-a : ℝ) : EReal) * f y -
      ((μ/2 * a * (1-a) * p (x-y)^2 : ℝ) : EReal)

theorem curvature_real_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E → ℝ} {f : E → EReal} {V : Set E} {μ : ℝ}
    (hp : normLaw p) (hf : SourceProper f) (hm : 0 ≤ μ)
    (hd : V ⊆ effectiveDomain f) (hv : Convex ℝ V) :
    normCurvature p f V μ ↔
      ∀ x ∈ V, ∀ y ∈ V, ∀ a : ℝ, 0 < a → a < 1 →
        (f (a • x + (1-a) • y)).toReal ≤ a * (f x).toReal + (1-a) * (f y).toReal -
          μ/2 * a * (1-a) * p (x-y)^2 := by
  have he (z : E) (hz : z ∈ V) : ((f z).toReal : EReal) = f z :=
    EReal.coe_toReal (hd hz).ne (hf.1 z)
  constructor
  · intro h x hx y hy a ha hb
    have hl := h.2.2.2.2.2 x hx y hy a ha hb
    have hz := hv hx hy ha.le (sub_nonneg.mpr hb.le) (by ring)
    rw [← he _ hz,← he x hx,← he y hy] at hl
    exact_mod_cast hl
  · intro h
    refine ⟨hp,hf,hm,hd,hv,?_⟩
    intro x hx y hy a ha hb
    have hz := hv hx hy ha.le (sub_nonneg.mpr hb.le) (by ring)
    rw [← he _ hz,← he x hx,← he y hy]
    exact_mod_cast (h x hx y hy a ha hb)

theorem curvature_ambient_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (V : Set E) (μ : ℝ) :
    normCurvature (fun x => ‖x‖) f V μ ↔
      SourceProper f ∧ 0 ≤ μ ∧ V ⊆ effectiveDomain f ∧ curvature f V μ := by
  have hp : normLaw (fun z : E => ‖z‖) :=
    ⟨norm_nonneg,fun _ => norm_eq_zero,fun a z => norm_smul a z,norm_add_le⟩
  exact ⟨fun h => h.2, fun h => ⟨hp,h⟩⟩

theorem curvature_supported_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : E → ℝ} {f : E → EReal} {μ : ℝ}
    (hp : normLaw p) (hf : SourceProper f) (hm : 0 ≤ μ) :
    normCurvature p f {x | (SourceSubdifferential f x).Nonempty} μ ↔ supportCurvature p f μ := by
  constructor
  · exact fun h => h.2.2.2.2
  · intro h
    refine ⟨hp,hf,hm,?_,h⟩
    rintro x ⟨g,hg⟩
    exact subgradient_point_finite f hf x g hg

end BanditRL.OnlineConvex

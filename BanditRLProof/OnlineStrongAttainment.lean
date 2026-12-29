import BanditRLProof.OnlineStrongConvexSubgradientIff
import Mathlib.Analysis.Normed.Module.FiniteDimension
/-!
Orabona v10, Appendix A.3 and Theorem 6.9 (printed pp. 291 and 66).
First attain an extended-real minimum on a compact set. For strong convexity,
one supporting functional bounds the sublevel through its point of support.
The carrier version requires closed restricted sublevels in the ambient space.
-/

open Set
namespace BanditRL.OnlineConvex

/-- Strong convexity on a convex carrier, with the quadratic term measured in the original norm. -/
def curvature {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (V : Set E) (μ : ℝ) : Prop :=
  Convex ℝ V ∧ ∀ x ∈ V, ∀ y ∈ V, ∀ a : ℝ, 0 < a → a < 1 →
    f (a • x + (1-a) • y) ≤
      (a : EReal) * f x + ((1-a : ℝ) : EReal) * f y -
        (((μ/2)*a*(1-a)*‖x-y‖^2 : ℝ) : EReal)

section
/-- An extended-real minimum exists on a compact set and is below positive infinity. -/
theorem compact_minimum :
  ∀ {X : Type*} [TopologicalSpace X] (f : X → EReal) (V : Set X),
    LowerSemicontinuous f → IsCompact V → (V ∩ effectiveDomain f).Nonempty →
    ∃ x ∈ V, IsMinOn f V x ∧ f x < ⊤ := by
  intro X _ f V hf hV h
  obtain ⟨p,hp,hfin⟩ := h
  obtain ⟨x,hx,hm⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨p,hp⟩ hV
    (hf.lowerSemicontinuousOn V)
  exact ⟨x,hx,hm,lt_of_le_of_lt (hm hp) hfin⟩

/-- Closed restricted sublevels suffice for attainment on any compact part of the carrier. -/
theorem compact_restricted {X : Type*} [TopologicalSpace X] (f : X → EReal) (V K : Set X)
    (hc : ∀ r : ℝ, IsClosed {x | x ∈ V ∧ f x ≤ (r : EReal)})
    (hk : IsCompact K) (hs : K ⊆ V) (hp : (K ∩ effectiveDomain f).Nonempty) :
    ∃ x ∈ K, IsMinOn f K x := by
  classical
  let F := fun x => if x ∈ V then f x else (⊤ : EReal)
  have he (x) (hx : x ∈ K) : F x = f x := if_pos (hs hx)
  have hF : SourceClosed F := by
    intro r
    have eq : {x | F x ≤ (r : EReal)} = {x | x ∈ V ∧ f x ≤ (r : EReal)} := by
      ext x
      by_cases hx : x ∈ V <;> simp [F,hx]
    rw [eq]
    exact hc r
  obtain ⟨p,hp,hf⟩ := hp
  have hp' : p ∈ effectiveDomain F := by
    change F p < ⊤
    rw [he p hp]
    exact hf
  obtain ⟨x,hx,hm,_⟩ := compact_minimum F K ((sourceClosed_iff_lowerSemicontinuous F).mp hF)
    hk ⟨p,hp,hp'⟩
  refine ⟨x,hx,?_⟩
  intro y hy
  simpa only [he x hx,he y hy] using (show F x ≤ F y from hm hy)
end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {V : Set E} {μ : ℝ}

/-- A support at p bounds the sublevel through p by a ball of radius twice the dual norm over μ. -/
theorem support_radius (hf : SourceProper f) (hd : V ⊆ effectiveDomain f)
    (hm : 0 < μ) (hc : curvature f V μ) {p : E} (hp : p ∈ V) {g : E →L[ℝ] ℝ}
    (hg : ∀ z ∈ V, f p + (g (z-p) : EReal) ≤ f z) {z : E} (hz : z ∈ V)
    (hle : f z ≤ f p) : ‖z-p‖ ≤ 2*‖g‖/μ := by
  have h := stronglyConvex_support_growth f V μ hf hc.1 hd hm.le hc.2 p hp g hg z hz
  have he := EReal.toReal_le_toReal hle (hf.1 z) (ne_of_lt (hd hp))
  have ha := (neg_le_abs (g (z-p))).trans (by simpa using g.le_opNorm (z-p) :
    |g (z-p)| ≤ ‖g‖ * ‖z-p‖)
  rw [le_div_iff₀ hm]
  by_contra! h'
  have hn : 0 < ‖z-p‖ := pos_of_mul_pos_left (by linarith [norm_nonneg g] :
    0 < ‖z-p‖ * μ) hm.le
  nlinarith [mul_lt_mul_of_pos_right h' hn]

/-- Two minimizing points in the finite carrier must coincide. -/
theorem minimizer_eq (hf : SourceProper f) (hd : V ⊆ effectiveDomain f)
    (hm : 0 < μ) (hc : curvature f V μ) {p q : E}
    (hp : p ∈ V) (hp' : IsMinOn f V p) (hq : q ∈ V) (hq' : IsMinOn f V q) :
    q = p := by
  have h := stronglyConvex_minimum_growth f V μ hf hc.1 hd hm.le hc.2 p hp hp' q hq
  have he := EReal.toReal_le_toReal (hq' hp) (hf.1 q) (ne_of_lt (hd hp))
  by_contra hn
  have hpos : 0 < μ/2 * ‖q-p‖^2 := by have := sub_ne_zero.mpr hn; positivity
  linarith

/-- A closed restricted sublevel and one feasible support give a unique constrained minimum. -/
theorem carrier_minimum :
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → EReal) (V : Set E) (μ : ℝ),
    SourceProper f → V ⊆ effectiveDomain f → 0 < μ → curvature f V μ →
    (∀ r : ℝ, IsClosed {x | x ∈ V ∧ f x ≤ (r : EReal)}) →
    (∃ p ∈ V, ∃ g : E →L[ℝ] ℝ, ∀ z ∈ V, f p + (g (z-p) : EReal) ≤ f z) →
    ∃! x, x ∈ V ∧ IsMinOn f V x := by
  intro E _ _ _ f V μ hf hd hm hc hclosed hsupport
  obtain ⟨p,hp,g,hg⟩ := hsupport
  letI := FiniteDimensional.proper ℝ E
  let K := {x | x ∈ V ∧ f x ≤ f p}
  have hpK : p ∈ K := ⟨hp,le_rfl⟩
  have hK : IsClosed K := by
    have h := hclosed (f p).toReal
    rw [EReal.coe_toReal (ne_of_lt (hd hp)) (hf.1 p)] at h
    exact h
  have ht : IsCompact K := by
    apply (isCompact_closedBall p (2*‖g‖/μ)).of_isClosed_subset hK
    intro z hz
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact support_radius hf hd hm hc hp hg hz.1 hz.2
  obtain ⟨x,hx,hmin⟩ := compact_restricted f V K hclosed ht (fun _ h => h.1)
    ⟨p,hpK,hd hp⟩
  have hv : IsMinOn f V x := by
    intro y hy
    rcases le_total (f y) (f p) with h | h
    · exact hmin (show y ∈ K from ⟨hy,h⟩)
    · exact hx.2.trans h
  exact ⟨x,⟨hx.1,hv⟩,fun _ hy => minimizer_eq hf hd hm hc hx.1 hv hy.1 hy.2⟩
end

section
/-- One supporting covector in linear coordinates locates a unique global minimizer. -/
theorem global_minimum :
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : ℕ) (e : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (f : E → EReal) (μ : ℝ),
    SourceProper f → SourceClosed f → 0 < μ → curvature f (effectiveDomain f) μ →
    (∃ p, (SourceSubdifferential (fun u => f (e.symm u)) (e p)).Nonempty) →
    ∃! x, ∀ z, f x ≤ f z := by
  intro E _ _ d e f μ hf hclosed hm hc hsub
  letI : FiniteDimensional ℝ E := e.symm.finiteDimensional
  obtain ⟨p,g,hg⟩ := hsub
  have hfcoord : SourceProper (fun u => f (e.symm u)) := by
    refine ⟨fun u => hf.1 (e.symm u), ?_⟩
    obtain ⟨w,r,hr⟩ := hf.2
    exact ⟨e w,r,by simpa only [LinearEquiv.symm_apply_apply] using hr⟩
  have hp : p ∈ effectiveDomain f := by
    have hd := subgradient_point_finite (fun u => f (e.symm u)) hfcoord (e p) g hg
    simpa only [effectiveDomain,mem_setOf_eq,LinearEquiv.symm_apply_apply] using hd
  let L : E →ₗ[ℝ] ℝ := (innerₗ (EuclideanSpace ℝ (Fin d)) g).comp e.toLinearMap
  let G : E →L[ℝ] ℝ := L.toContinuousLinearMap
  have hG (z) : G z = inner ℝ g (e z) := rfl
  have hs : ∀ z ∈ effectiveDomain f, f p + (G (z-p) : EReal) ≤ f z := by
    intro z _
    have h := hg (e z)
    change f (e.symm (e p)) + (inner ℝ g (e z - e p) : EReal) ≤ f (e.symm (e z)) at h
    simpa only [LinearEquiv.symm_apply_apply,hG,map_sub] using h
  have hcut (r : ℝ) : IsClosed {x | x ∈ effectiveDomain f ∧ f x ≤ (r : EReal)} := by
    have he : {x | x ∈ effectiveDomain f ∧ f x ≤ (r : EReal)} =
        {x | f x ≤ (r : EReal)} := by
      ext x
      exact ⟨fun h => h.2,fun h => ⟨lt_of_le_of_lt h (EReal.coe_lt_top r),h⟩⟩
    rw [he]
    exact hclosed r
  obtain ⟨x,hx,hu⟩ := carrier_minimum f (effectiveDomain f) μ hf (Subset.refl _) hm hc
    hcut ⟨p,hp,G,hs⟩
  refine ⟨x,?_,?_⟩
  · intro z
    by_cases hz : f z < ⊤
    · exact hx.2 hz
    · exact le_top.trans (le_of_not_gt hz)
  · intro y hy
    exact hu y ⟨lt_of_le_of_lt (hy p) hp,fun {z} _ => hy z⟩
end

section
/-- Reuse the result for a real regularizer on a feasible set, with support only on that set. -/
theorem real_minimum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → ℝ) (V : Set E) (μ : ℝ)
    (hm : 0 < μ) (hc : StrongConvexOn V μ f)
    (hclosed : ∀ r : ℝ, IsClosed {x | x ∈ V ∧ f x ≤ r})
    (hs : ∃ p ∈ V, ∃ g : E →L[ℝ] ℝ, ∀ z ∈ V, f p + g (z-p) ≤ f z) :
    ∃! x, x ∈ V ∧ IsMinOn f V x := by
  obtain ⟨p,hp,g,hg⟩ := hs
  let F : E → EReal := fun x => (f x : EReal)
  have hf : SourceProper F := ⟨fun x => EReal.coe_ne_bot _,p,f p,rfl⟩
  have hd : V ⊆ effectiveDomain F := fun _ _ => EReal.coe_lt_top _
  have he : curvature F V μ := by
    refine ⟨hc.1,?_⟩
    intro x hx y hy a ha ha'
    have h := hc.2 hx hy ha.le (sub_nonneg.mpr ha'.le) (by ring)
    simp only [smul_eq_mul] at h
    simp only [F,← EReal.coe_mul,← EReal.coe_add,← EReal.coe_sub,EReal.coe_le_coe_iff]
    linarith
  have hcut (r : ℝ) : IsClosed {x | x ∈ V ∧ F x ≤ (r : EReal)} := by
    simpa only [F,EReal.coe_le_coe_iff] using hclosed r
  have hG : ∀ z ∈ V, F p + (g (z-p) : EReal) ≤ F z := by
    intro z hz
    simpa only [F,← EReal.coe_add,EReal.coe_le_coe_iff] using hg z hz
  have heq (x) : IsMinOn F V x ↔ IsMinOn f V x := by
    constructor <;> intro h z hz <;> exact (by simpa only [F,EReal.coe_le_coe_iff] using h hz)
  simpa only [heq] using carrier_minimum F V μ hf hd hm he hcut ⟨p,hp,g,hG⟩
end

end BanditRL.OnlineConvex

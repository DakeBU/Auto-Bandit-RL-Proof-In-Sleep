import BanditRLProof.OnlineStrongAttainment
import BanditRLProof.OnlineLeaderBalance

/-!
Orabona v10, Lemmas 7.5 and 7.7 (printed pp. 101–103).
Use zero-based dates and the existing extended-real leader choices.
For the ordinary step take any feasible comparison point. The assumptions
on the current objective alone need not ensure the next choice exists.
-/

open Set BanditRL.OnlineConvex
noncomputable section
namespace BanditRL.OnlineLearning.Leader

/-- Finite values on V, strong convexity, ambient closedness of restricted sublevels and one support. -/
def regularOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Set E) (F : E → EReal) (μ : ℝ) : Prop :=
  0 < μ ∧ (∀ z ∈ V, ((F z).toReal : EReal) = F z) ∧
    StrongConvexOn V μ (fun z => (F z).toReal) ∧
    (∀ r : ℝ, IsClosed {z | z ∈ V ∧ F z ≤ (r : EReal)}) ∧
    ∃ p ∈ V, ∃ g : E →L[ℝ] ℝ, ∀ z ∈ V, (F p).toReal + g (z-p) ≤ (F z).toReal

/-- The stability inequalities with the regularizer difference evaluated at a specified point w. -/
def stepBounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : ℕ → E → ℝ) (ℓ : ℕ → E → EReal) (t : ℕ) (x y w : E)
    (μ : ℝ) (g : E →L[ℝ] ℝ) : Prop :=
  let S := (obj ψ ℓ t x).toReal - (obj ψ ℓ (t+1) y).toReal + (ℓ t x).toReal
  let D := ψ t w - ψ (t+1) w
  S ≤ g (x-y) - μ/2*‖x-y‖^2 + D ∧
    g (x-y) - μ/2*‖x-y‖^2 + D ≤ ‖g‖^2/(2*μ) + D

section
/-- A single supporting point suffices for a unique decision at time t. -/
theorem unique_choice :
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Set E) (ψ : ℕ → E → ℝ) (ℓ : ℕ → E → EReal) (t : ℕ) (μ : ℝ),
    regularOn V (obj ψ ℓ t) μ → ∃! x, x ∈ choices V ψ ℓ t := by
  intro E _ _ _ V ψ ℓ t μ h
  obtain ⟨hm,hfin,hstrong,hclosed,hs⟩ := h
  let F := obj ψ ℓ t
  have hle (a : E) (ha : a ∈ V) (b : E) (hb : b ∈ V) :
      (F a).toReal ≤ (F b).toReal ↔ F a ≤ F b := by
    rw [← EReal.coe_le_coe_iff]
    exact (congrArg₂ (· ≤ ·) (hfin a ha) (hfin b hb)).to_iff
  have hc (r : ℝ) : IsClosed {z | z ∈ V ∧ (F z).toReal ≤ r} := by
    have he : {z | z ∈ V ∧ (F z).toReal ≤ r} = {z | z ∈ V ∧ F z ≤ (r : EReal)} := by
      ext z
      simp only [mem_setOf_eq]
      apply and_congr_right
      intro hz
      rw [← EReal.coe_le_coe_iff]
      change (((obj ψ ℓ t z).toReal : EReal) ≤ ↑r) ↔ _
      rw [hfin z hz]
    rw [he]
    exact hclosed r
  obtain ⟨x,hx,hu⟩ := real_minimum (fun z => (F z).toReal) V μ hm hstrong hc hs
  refine ⟨x,⟨hx.1,fun y hy => (hle x hx.1 y hy).mp (hx.2 hy)⟩,?_⟩
  intro y hy
  exact hu y ⟨hy.1,fun {z} hz => (hle y hy.1 z hz).mpr (hy.2 z hz)⟩
end

section
/-- A finite extended sum forces both inputs to be finite, even before applying toReal. -/
theorem split_finite {a b : EReal} (h : ((a+b).toReal : EReal) = a+b) :
    (a.toReal : EReal) = a ∧ (b.toReal : EReal) = b ∧
    (a+b).toReal = a.toReal + b.toReal := by
  have hb := EReal.add_ne_bot_iff.mp (show a+b ≠ ⊥ by rw [← h]; exact EReal.coe_ne_bot _)
  have ht := (EReal.add_ne_top_iff_ne_top₂ hb.1 hb.2).mp
    (show a+b ≠ ⊤ by rw [← h]; exact EReal.coe_ne_top _)
  have ha := EReal.coe_toReal ht.1 hb.1
  have hc := EReal.coe_toReal ht.2 hb.2
  refine ⟨ha,hc,EReal.coe_eq_coe_iff.mp ?_⟩
  rw [h,EReal.coe_add,ha,hc]

variable {E : Type*} {ψ : ℕ → E → ℝ} {ℓ : ℕ → E → EReal} {t : ℕ}

/-- The objective advances by the current loss and the change of regularizer. -/
theorem obj_update (ψ : ℕ → E → ℝ) (ℓ : ℕ → E → EReal) (t : ℕ) (z : E) :
    obj ψ ℓ (t+1) z = obj ψ ℓ t z + ℓ t z + ((ψ (t+1) z - ψ t z : ℝ) : EReal) := by
  unfold obj
  rw [Finset.sum_range_succ]
  have he : (ψ (t+1) z : EReal) = (ψ t z : EReal) + ((ψ (t+1) z - ψ t z : ℝ) : EReal) := by
    rw [← EReal.coe_add,add_sub_cancel]
  conv => lhs; rw [he]
  rw [add_assoc,add_comm ((ψ (t+1) z - ψ t z : ℝ) : EReal),← add_assoc,← add_assoc]

/-- Translate the update to real numbers only after establishing finiteness. -/
theorem update_real {z : E}
    (h : ((obj ψ ℓ t z + ℓ t z).toReal : EReal) = obj ψ ℓ t z + ℓ t z) :
    (obj ψ ℓ (t+1) z).toReal =
      (obj ψ ℓ t z).toReal + (ℓ t z).toReal + (ψ (t+1) z - ψ t z) := by
  rw [obj_update,← (split_finite h).2.2]
  conv => lhs; rw [← h,← EReal.coe_add,EReal.toReal_coe]
end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Set E} {ψ : ℕ → E → ℝ} {ℓ : ℕ → E → EReal} {t : ℕ} {μ : ℝ} {x y : E}

/-- A supporting functional bounds the improvement by a linear gain minus curvature. -/
theorem support_improvement {f : E → ℝ} (hm : 0 < μ) (hc : StrongConvexOn V μ f)
    (hx : x ∈ V) (hy : y ∈ V) (g : E →L[ℝ] ℝ)
    (hs : ∀ z ∈ V, f x + g (z-x) ≤ f z) :
    f x - f y ≤ g (x-y) - μ/2*‖x-y‖^2 := by
  let F : E → EReal := fun z => (f z : EReal)
  have hf : SourceProper F := ⟨fun _ => EReal.coe_ne_bot _,x,f x,rfl⟩
  have hd : V ⊆ effectiveDomain F := fun _ _ => EReal.coe_lt_top _
  have he : curvature F V μ := by
    refine ⟨hc.1,?_⟩
    intro u hu v hv a ha ha'
    have h := hc.2 hu hv ha.le (sub_nonneg.mpr ha'.le) (by ring)
    simp only [smul_eq_mul] at h
    simp only [F,← EReal.coe_mul,← EReal.coe_add,← EReal.coe_sub,EReal.coe_le_coe_iff]
    linarith
  have hG : ∀ z ∈ V, F x + (g (z-x) : EReal) ≤ F z := by
    intro z hz
    simpa only [F,← EReal.coe_add,EReal.coe_le_coe_iff] using hs z hz
  have h := stronglyConvex_support_growth F V μ hf hc.1 hd hm.le he.2 x hx g hG y hy
  simp only [F,EReal.toReal_coe,norm_sub_rev y x,map_sub] at h
  rw [map_sub]
  linarith

/-- Optimize the scalar quadratic, including the zero functional. -/
theorem dual_cost (hm : 0 < μ) (g : E →L[ℝ] ℝ) (u : E) (D : ℝ) :
    g u - μ/2*‖u‖^2 + D ≤ ‖g‖^2/(2*μ) + D := by
  have h := le_trans (le_abs_self (g u)) (by simpa using g.le_opNorm u :
    |g u| ≤ ‖g‖ * ‖u‖)
  apply add_le_add_left
  rw [le_div_iff₀ (by positivity : 0 < 2*μ)]
  nlinarith [sq_nonneg (μ * ‖u‖ - ‖g‖),mul_le_mul_of_nonneg_right h hm.le]
end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Set E} {ψ : ℕ → E → ℝ} {ℓ : ℕ → E → EReal} {t : ℕ} {μ : ℝ} {x y : E}

/-- A loss support at a leader also supports the objective with this loss included. -/
theorem add_loss_support (hx : x ∈ choices V ψ ℓ t)
    (hf : ∀ z ∈ V, let a := obj ψ ℓ t z + ℓ t z; (a.toReal : EReal) = a)
    (g : E →L[ℝ] ℝ) (hg : ∀ z ∈ V, ℓ t x + (g (z-x) : EReal) ≤ ℓ t z)
    (z : E) (hz : z ∈ V) :
    (obj ψ ℓ t x + ℓ t x).toReal + g (z-x) ≤ (obj ψ ℓ t z + ℓ t z).toReal := by
  obtain ⟨fx,lx,sx⟩ := split_finite (hf x hx.1)
  obtain ⟨fz,lz,sz⟩ := split_finite (hf z hz)
  have ho : (obj ψ ℓ t x).toReal ≤ (obj ψ ℓ t z).toReal := by
    rw [← EReal.coe_le_coe_iff,fx,fz]
    exact hx.2 z hz
  have hl : (ℓ t x).toReal + g (z-x) ≤ (ℓ t z).toReal := by
    rw [← EReal.coe_le_coe_iff,EReal.coe_add,lx,lz]
    exact hg z hz
  rw [sx,sz,add_assoc]
  exact add_le_add ho hl

/-- Ordinary stability uses curvature before the regularizer changes and evaluates its change at y. -/
theorem ordinary_step :
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Set E) (ψ : ℕ → E → ℝ) (ℓ : ℕ → E → EReal) (t : ℕ) (μ : ℝ)
    (x y : E) (g : E →L[ℝ] ℝ),
    x ∈ choices V ψ ℓ t → y ∈ V → 0 < μ →
    (∀ z ∈ V, let a := obj ψ ℓ t z + ℓ t z; (a.toReal : EReal) = a) →
    StrongConvexOn V μ (fun z => (obj ψ ℓ t z + ℓ t z).toReal) →
    (∀ z ∈ V, ℓ t x + (g (z-x) : EReal) ≤ ℓ t z) →
    stepBounds ψ ℓ t x y y μ g := by
  intro E _ _ V ψ ℓ t μ x y g hx hy hm hf hc hg
  have hi := support_improvement hm hc hx.1 hy g (add_loss_support hx hf g hg)
  refine ⟨?_,dual_cost hm g (x-y) _⟩
  rw [(split_finite (hf x hx.1)).2.2,(split_finite (hf y hy)).2.2] at hi
  rw [update_real (hf y hy)]
  linarith
end

section
/-- When x minimizes the penalty increment, the support transfers to the next objective. -/
theorem proximal_step :
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Set E) (ψ : ℕ → E → ℝ) (ℓ : ℕ → E → EReal) (t : ℕ) (μ : ℝ) (x : E),
    x ∈ choices V ψ ℓ t → IsMinOn (fun z => ψ (t+1) z - ψ t z) V x →
    regularOn V (obj ψ ℓ (t+1)) μ →
    (∃! y, y ∈ choices V ψ ℓ (t+1)) ∧
    ∀ y ∈ V, ∀ g : E →L[ℝ] ℝ, (∀ z ∈ V, ℓ t x + (g (z-x) : EReal) ≤ ℓ t z) →
      stepBounds ψ ℓ t x y x μ g := by
  intro E _ _ _ V ψ ℓ t μ x hx hp hr
  refine ⟨unique_choice V ψ ℓ (t+1) μ hr,?_⟩
  intro y hy g hg
  have hf : ∀ z ∈ V, let a := obj ψ ℓ t z + ℓ t z; (a.toReal : EReal) = a := by
    intro z hz
    have h := hr.2.1 z hz
    rw [obj_update] at h
    exact (split_finite h).1
  have hs (z) (hz : z ∈ V) :
      (obj ψ ℓ (t+1) x).toReal + g (z-x) ≤ (obj ψ ℓ (t+1) z).toReal := by
    have hl := add_loss_support hx hf g hg z hz
    rw [(split_finite (hf x hx.1)).2.2,(split_finite (hf z hz)).2.2] at hl
    rw [update_real (hf x hx.1),update_real (hf z hz)]
    have hd : ψ (t+1) x - ψ t x ≤ ψ (t+1) z - ψ t z := hp hz
    linarith
  have hi := support_improvement hr.1 hr.2.2.1 hx.1 hy g hs
  refine ⟨?_,dual_cost hr.1 g (x-y) _⟩
  rw [update_real (hf x hx.1)] at hi
  linarith
end

end BanditRL.OnlineLearning.Leader

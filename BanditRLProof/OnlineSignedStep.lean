import BanditRLProof.OnlineMirrorBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, p. 93.
Control displacement for an arbitrary real step.
-/

open BanditRL.OnlineBregman BanditRL.OnlineLearning.GroupNorm

noncomputable section

namespace BanditRL.OnlineConvex

theorem signed_update_variation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {ψ : E → ℝ} {V : Set E} (hc : Convex ℝ V)
    {u z : E} (hz : z ∈ V) (du : DifferentiableAt ℝ ψ u) (dz : DifferentiableAt ℝ ψ z)
    {η : ℝ} {g : E}
    (hmin : IsMinOn (fun x => divergence ψ x u + η * inner ℝ g x) V z) :
    ∀ v ∈ V, 0 ≤ inner ℝ (η • g + gradient ψ z - gradient ψ u) (v-z) := by
  have min1 : z ∈ mirrorCandidates ψ V 1 (η • g) u := by
    refine ⟨hz, ?_⟩
    intro y hy
    simpa only [div_self one_ne_zero, one_mul, real_inner_smul_left, add_comm] using hmin hy
  exact fun v hv => by
    simpa only [one_smul] using
      (mirror_variation hc du dz zero_lt_one min1 hv).1

theorem symmetric_gap_lower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {p : E → ℝ} (hp : normLaw p) {ψ : E → ℝ} {V : Set E} {μ : ℝ} (hm : 0 < μ)
    (hc : Convex ℝ V)
    (hs : ∀ x ∈ V, ∀ y ∈ V, ∀ a : ℝ, 0 < a → a < 1 →
      ψ (a • x + (1-a) • y) ≤ a * ψ x + (1-a) * ψ y - μ/2 * a * (1-a) * p (x-y)^2)
    {u z : E} (hu : u ∈ V) (hz : z ∈ V)
    (du : DifferentiableAt ℝ ψ u) (dz : DifferentiableAt ℝ ψ z) :
    μ * p (z-u)^2 ≤ divergence ψ u z + divergence ψ z u ∧
    divergence ψ u z + divergence ψ z u = inner ℝ (gradient ψ z - gradient ψ u) (z-u) := by
  have gap := (strong_gap hp ψ V μ hm hc hs).2
  have left := gap u hu z hz dz
  have right := gap z hz u hu du
  have flip : p (u-z) = p (z-u) := by
    simpa only [neg_one_smul, neg_sub, abs_neg, abs_one, one_mul] using hp.2.2.1 (-1) (z-u)
  rw [flip] at left
  constructor
  · linarith only [left, right]
  · rw [add_comm]
    simpa only [divergence_self, sub_zero] using
      (three_point_affine ψ u z z dz).1 du

theorem signed_update_control {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {p : E → ℝ} (hp : normLaw p) {ψ : E → ℝ} {V : Set E} {μ : ℝ} (hm : 0 < μ)
    (hc : Convex ℝ V)
    (hs : ∀ x ∈ V, ∀ y ∈ V, ∀ a : ℝ, 0 < a → a < 1 →
      ψ (a • x + (1-a) • y) ≤ a * ψ x + (1-a) * ψ y - μ/2 * a * (1-a) * p (x-y)^2)
    {u z : E} (hu : u ∈ V) (hz : z ∈ V)
    (du : DifferentiableAt ℝ ψ u) (dz : DifferentiableAt ℝ ψ z)
    {η : ℝ} {g : E}
    (hmin : IsMinOn (fun x => divergence ψ x u + η * inner ℝ g x) V z) :
    μ * p (z-u)^2 ≤ -η * inner ℝ g (z-u) ∧
    p (z-u) ≤ |η| / μ * dualSize p g ∧
    μ/2 * p (u-z)^2 ≤ divergence ψ z u := by
  obtain ⟨low, eq⟩ := symmetric_gap_lower hp hm hc hs hu hz du dz
  have opt := signed_update_variation hc hz du dz hmin u hu
  rw [eq] at low
  rw [show u-z = -(z-u) from (neg_sub _ _).symm, inner_neg_right, inner_sub_left,
    inner_add_left, real_inner_smul_left] at opt
  rw [inner_sub_left] at low
  have neg : μ * p (z-u)^2 ≤ -η * inner ℝ g (z-u) := by linarith only [opt, low]
  refine ⟨neg, ?_, ?_⟩
  · obtain ⟨_, dn, bound⟩ := dual_bounds hp g
    have h : μ * p (z-u)^2 ≤ |η| * (dualSize p g * p (z-u)) := by
      refine neg.trans ((le_abs_self _).trans ?_)
      rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left (bound _) (abs_nonneg _)
    rcases (hp.1 (z-u)).eq_or_lt with h0 | hpos
    · rw [← h0]
      exact mul_nonneg (div_nonneg (abs_nonneg _) hm.le) dn
    · have h' : μ * p (z-u) ≤ |η| * dualSize p g := by
        apply le_of_mul_le_mul_right _ hpos
        linarith only [h]
      rw [div_mul_eq_mul_div, le_div_iff₀ hm, mul_comm]
      exact h'
  · have flip : p (u-z) = p (z-u) := by
      simpa only [neg_one_smul, neg_sub, abs_neg, abs_one, one_mul] using hp.2.2.1 (-1) (z-u)
    rw [flip]
    exact (strong_gap hp ψ V μ hm hc hs).2 z hz u hu du

end BanditRL.OnlineConvex

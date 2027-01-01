import BanditRLProof.OnlineSignedStep
import BanditRLProof.OnlineTruncatedPenalty

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, p. 93.
Apply the positive step and isolate the incorrect sign.
-/

open BanditRL.OnlineBregman BanditRL.OnlineLearning.GroupNorm

noncomputable section

namespace BanditRL.OnlineConvex

theorem positive_update_distance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {p : E → ℝ} (hp : normLaw p) {ψ : E → ℝ} {X V : Set E} {μ : ℝ} (hm : 0 < μ)
    (hX : Convex ℝ X ∧ DifferentiableOn ℝ ψ (interior X))
    (hs : ∀ x ∈ X, ∀ y ∈ X, ∀ a : ℝ, 0 < a → a < 1 →
      ψ (a • x + (1-a) • y) ≤ a * ψ x + (1-a) * ψ y - μ/2 * a * (1-a) * p (x-y)^2)
    (hV : V.Nonempty ∧ Convex ℝ V ∧ IsClosed V ∧ V ⊆ X)
    {u z : E} (hu : u ∈ V ∩ interior X) (hz : z ∈ V ∩ interior X)
    {η : ℝ} (hη : 0 < η) {g : E}
    (hmin : IsMinOn (fun x => divergence ψ x u + η * inner ℝ g x) V z) :
    p (z-u) ≤ η / μ * dualSize p g := by
  have du := hX.2.differentiableAt (isOpen_interior.mem_nhds hu.2)
  have dz := hX.2.differentiableAt (isOpen_interior.mem_nhds hz.2)
  have sub := hV.2.2.2
  have step := signed_update_control hp hm hV.2.1
    (fun x hx y hy => hs x (sub hx) y (sub hy)) hu.1 hz.1 du dz hmin
  simpa only [abs_of_pos hη] using step.2.1

theorem adjusted_update_charge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {p : E → ℝ} (hp : normLaw p) {ψ : E → ℝ} {V : Set E} {μ : ℝ} (hm : 0 < μ)
    (hc : Convex ℝ V)
    (hs : ∀ x ∈ V, ∀ y ∈ V, ∀ a : ℝ, 0 < a → a < 1 →
      ψ (a • x + (1-a) • y) ≤ a * ψ x + (1-a) * ψ y - μ/2 * a * (1-a) * p (x-y)^2)
    {u z : E} (hu : u ∈ V) (hz : z ∈ V)
    (du : DifferentiableAt ℝ ψ u) (dz : DifferentiableAt ℝ ψ z)
    {η : ℝ} (hη : 0 < η) (e h : E)
    (hmin : IsMinOn (fun x => divergence ψ x u + η * inner ℝ (e+h) x) V z) :
    inner ℝ e (u-z) - 1 / η * divergence ψ z u ≤
      η * (dualSize p e ^ 2 - max (dualSize p e - dualSize p (e+h)) 0 ^ 2) / (2 * μ) ∧
    η * (dualSize p e ^ 2 - max (dualSize p e - dualSize p (e+h)) 0 ^ 2) / (2 * μ) ≤
      η * dualSize p e * min (dualSize p e) (2 * dualSize p (e+h)) / (2 * μ) := by
  obtain ⟨_, hv, hD⟩ := signed_update_control hp hm hc hs hu hz du dz hmin
  have flip : p (u-z) = p (z-u) := by
    simpa only [neg_one_smul, neg_sub, abs_neg, abs_one, one_mul] using hp.2.2.1 (-1) (z-u)
  rw [abs_of_pos hη] at hv
  exact prediction_charge hp e (e+h) (u-z) η μ (divergence ψ z u) hη hm (flip.le.trans hv) hD

theorem signed_scalar_obstruction (η : ℝ) (hne : η ≠ 0) :
    IsMinOn (fun x : ℝ => x^2 / 2 + η * x) Set.univ (-η) ∧
    (∀ v : ℝ, 0 ≤ (η + (-η) - 0) * (v-(-η))) ∧
    ¬ ((-η)^2 ≤ η * (-η)) ∧
    (η < 0 → ¬ (|-η| ≤ η)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x _
    change (-η)^2 / 2 + η * -η ≤ x^2 / 2 + η * x
    linarith only [sq_nonneg (x+η)]
  · intro v
    simp
  · intro h
    linarith only [h, sq_pos_of_ne_zero hne]
  · intro h
    exact not_le.mpr (h.trans_le (abs_nonneg _))

end BanditRL.OnlineConvex

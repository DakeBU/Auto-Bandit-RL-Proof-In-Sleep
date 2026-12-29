import BanditRLProof.OnlineMirrorBound

/-!
Orabona, arXiv 1912.13213v10, Algorithm 6.1 through Lemma 6.10, pp. 65–67. Construct the whole finite
trajectory from the given feedback and steps, including the last update.
-/

open BanditRL.OnlineBregman BanditRL.OnlinePrescientBregman
open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader
open Finset Filter
open scoped Topology

noncomputable section

namespace BanditRL.OnlineConvex

/-- The actual predictions and final update on a finite horizon, certified by the partial iteration. -/
def mirrorPlays {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E → ℝ) (X V : Set E) (x₀ : E) (η : ℕ → ℝ) (g x : ℕ → E) (T : ℕ) : Prop :=
  x 0 = x₀ ∧
  (∀ t ≤ T, x t ∈ V ∩ interior X ∧ mirrorTrace ψ V x₀ η g t = some (x t)) ∧
  ∀ t < T, mirrorCandidates ψ V (η t) (g t) (x t) = {x (t+1)}

theorem mirror_plays :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (p ψ : E → ℝ) (X V : Set E) (μ : ℝ), mirrorModel p ψ X V μ →
    ∀ x₀ ∈ V ∩ interior X, ∀ (η : ℕ → ℝ) (g : ℕ → E) (T : ℕ),
      (∀ t < T, 0 < η t) → ∃ x, mirrorPlays ψ X V x₀ η g x T := by
  intro E inst ip fd p ψ X V μ m x₀ hx₀ η g T hη
  have hatt (t : ℕ) (ht : t < T) (x : E) (hx : x ∈ V ∩ interior X)
      (_ : mirrorTrace ψ V x₀ η g t = some x) : (mirrorCandidates ψ V (η t) (g t) x).Nonempty := by
    obtain ⟨z,_,hz⟩ := step_ready p ψ X V μ m x hx _ (hη t ht) (g t)
    rw [hz]
    exact Set.singleton_nonempty z
  have ht := stays_interior ψ X V m.1 x₀ hx₀ η g T hη hatt
  let x := fun t => (mirrorTrace ψ V x₀ η g t).getD x₀
  have htr (t : ℕ) (hi : t ≤ T) :
      x t ∈ V ∩ interior X ∧ mirrorTrace ψ V x₀ η g t = some (x t) := by
    obtain ⟨z,hz,he⟩ := ht t hi
    simp [x,he,hz]
  refine ⟨x,rfl,htr,?_⟩
  intro t hi
  obtain ⟨hy,he⟩ := htr t hi.le
  obtain ⟨z,_,hz⟩ := step_ready p ψ X V μ m _ hy _ (hη t hi) (g t)
  have hmem := ((mirror_protocol ψ V x₀ η g).2.2 t _ he).2 _ (htr (t+1) hi).2
  rw [hz,Set.mem_singleton_iff] at hmem
  rw [hz,hmem]

theorem plays_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p ψ : E → ℝ} {X V : Set E} {μ : ℝ} (m : mirrorModel p ψ X V μ)
    {x₀ : E} {η : ℕ → ℝ} {g x : ℕ → E} {T : ℕ} (h : mirrorPlays ψ X V x₀ η g x T)
    {t : ℕ} (ht : t < T) (hη : 0 < η t) {ℓ : E → ℝ}
    (hg : g t ∈ SourceSubdifferential (restrictedPenalty V ℓ) (x t)) {u : E} (hu : u ∈ V) :
    ℓ (x t) - ℓ u ≤ (divergence ψ u (x t) - divergence ψ u (x (t+1))) * (η t)⁻¹ +
      η t / (2*μ) * (dualSize p (g t))^2 := by
  have hz : x (t+1) ∈ mirrorCandidates ψ V (η t) (g t) (x t) := by
    rw [h.2.2 t ht]
    exact rfl
  obtain ⟨_,ha,hb,hc⟩ := mirror_bound p ψ X V μ m _ (h.2.1 t ht.le).1 _ hη _ _ hg _ hz u hu
  apply le_of_mul_le_mul_left _ hη
  refine (ha.trans (hb.trans hc)).trans (le_of_eq ?_)
  rw [mul_add,← mul_assoc,mul_comm (η t) (divergence _ _ _ - _),mul_assoc,
    mul_inv_cancel₀ hη.ne',mul_one]
  ring

end BanditRL.OnlineConvex

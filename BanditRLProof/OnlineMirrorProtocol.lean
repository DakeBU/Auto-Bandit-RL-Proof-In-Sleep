import BanditRLProof.OnlinePrescientBregman

/-!
Orabona, arXiv 1912.13213v10, Algorithm 6.1, p. 65. Reuse the partial Bregman iteration and identify the
solution set and the information needed for each prediction.
-/

open BanditRL.OnlineBregman BanditRL.OnlinePrescientBregman

noncomputable section

namespace BanditRL.OnlineConvex

/-- Linear feedback cost with a positive multiple of the divergence, minimized over V. -/
def mirrorCandidates {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E → ℝ) (V : Set E) (η : ℝ) (g x : E) : Set E :=
  {z | z ∈ V ∧ IsMinOn (fun y => inner ℝ g y + (1/η) * divergence ψ y x) V z}

/-- Partial mirror iteration. Index zero is the initial prediction, before any feedback. -/
def mirrorTrace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E → ℝ) (V : Set E) (x₀ : E) (η : ℕ → ℝ) (g : ℕ → E) : ℕ → Option E :=
  iterate V ψ η (fun t z => (inner ℝ (g t) z : EReal)) x₀

theorem linear_choice_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E → ℝ) (V : Set E) (η : ℝ) (g x z : E) :
    (z ∈ V ∧ IsMinOn (fun y => (inner ℝ g y : EReal) +
      ((η⁻¹ * divergence ψ y x : ℝ) : EReal)) V z) ↔
      z ∈ mirrorCandidates ψ V η g x := by
  have cmp (y : E) :
      (inner ℝ g z : EReal) + ((η⁻¹ * divergence ψ z x : ℝ) : EReal) ≤
        (inner ℝ g y : EReal) + ((η⁻¹ * divergence ψ y x : ℝ) : EReal) ↔
      inner ℝ g z + (1/η) * divergence ψ z x ≤ inner ℝ g y + (1/η) * divergence ψ y x := by
    rw [← EReal.coe_add,← EReal.coe_add,EReal.coe_le_coe_iff,one_div]
  exact and_congr_right fun _ => ⟨fun h y hy => (cmp y).mp (h hy),
    fun h y hy => (cmp y).mpr (h hy)⟩

theorem mirror_protocol :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ψ : E → ℝ) (V : Set E) (x₀ : E) (η : ℕ → ℝ) (g : ℕ → E),
    mirrorTrace ψ V x₀ η g 0 = some x₀ ∧
    (∀ (t : ℕ) (η' : ℕ → ℝ) (g' : ℕ → E), (∀ i < t, η i = η' i) →
      (∀ i < t, g i = g' i) → mirrorTrace ψ V x₀ η g t = mirrorTrace ψ V x₀ η' g' t) ∧
    ∀ t x, mirrorTrace ψ V x₀ η g t = some x →
      let S := mirrorCandidates ψ V (η t) (g t) x
      (mirrorTrace ψ V x₀ η g (t+1) = none ↔ ¬ S.Nonempty) ∧
      ∀ z, mirrorTrace ψ V x₀ η g (t+1) = some z → z ∈ S := by
  intro E inst ip fd ψ V x₀ η g
  refine ⟨rfl,?_,?_⟩
  · intro t η' g' hr hg
    exact iterate_prefix V ψ η η' (fun i z => (inner ℝ (g i) z : EReal))
      (fun i z => (inner ℝ (g' i) z : EReal)) x₀ t hr
      (fun i hi => congrArg (fun v : E => fun z => (inner ℝ v z : EReal)) (hg i hi))
  · intro t x hx S
    have eq : mirrorTrace ψ V x₀ η g (t+1) =
        advance V ψ (η t) (fun z => (inner ℝ (g t) z : EReal)) x := by
      unfold mirrorTrace at hx ⊢
      rw [iterate,hx]
      rfl
    rw [eq,advance_none_iff]
    refine ⟨not_congr ?_,?_⟩
    · exact exists_congr fun z => linear_choice_iff ψ V (η t) (g t) x z
    · intro z hz
      exact (linear_choice_iff ψ V (η t) (g t) x z).mp (advance_some_spec _ _ _ _ _ _ hz)

end BanditRL.OnlineConvex

import BanditRLProof.RL.EliminationSet
import Mathlib.Data.Set.Finite.Lemmas

/-!
Agarwal et al., June 27, 2026. Algorithm 8, p. 99. Choose a maximizer in every nonempty
feasible subset of a finite class using one choice rule for all histories.
-/

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- A feasible candidate maximizing the supplied prediction over the current set. -/
def optimistic {G : Type*} (H : ℕ) (R : ℝ) (u : G → ℝ)
    (e : ℕ → ℕ → G → ℝ) (t : ℕ) (g : G) : Prop :=
  g ∈ survivors H R e t ∧ ∀ j ∈ survivors H R e t, u j ≤ u g

theorem optimistic_selection :
  ∀ {G : Type*} [Finite G] [Nonempty G] (H : ℕ) (R : ℝ) (u : G → ℝ),
    ∃ choose : (ℕ → ℕ → G → ℝ) → ℕ → G,
    (∀ e t, (survivors H R e t).Nonempty → optimistic H R u e t (choose e t)) ∧
    ∀ e e' t, (∀ i < t, ∀ h < H, ∀ g, e i h g = e' i h g) →
      choose e t = choose e' t := by
  intro G _ _ H R u
  have pick (C : Set G) : ∃ g, C.Nonempty → g ∈ C ∧ ∀ j ∈ C, u j ≤ u g := by
    by_cases hc : C.Nonempty
    · obtain ⟨g,hg,hu⟩ := Set.exists_max_image C u (Set.toFinite C) hc
      exact ⟨g,fun _ => ⟨hg,hu⟩⟩
    · exact ⟨Classical.arbitrary G,fun h => (hc h).elim⟩
  let a := fun C => Classical.choose (pick C)
  refine ⟨fun e t => a (survivors H R e t),fun e t => Classical.choose_spec (pick _),?_⟩
  intro e e' t he
  exact congrArg a ((prefix_sets H R e).2.2 e' t he)

end BanditRLProof.RL.BellmanRank

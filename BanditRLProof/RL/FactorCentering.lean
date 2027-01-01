import BanditRLProof.RL.EuclideanFactors

/-!
Agarwal et al., June 27, 2026. Weight translation on p. 97. Obtain common finite bounds
before shifting a zero column to a zero vector in the same dimension.
-/

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- Translate a weight map by subtracting its value at a designated index. -/
def recenter {F : Type*} {d : ℕ} (W : F → EuclideanSpace ℝ (Fin d)) (z g : F) :=
  W g - W z

/-- Uniform bounds for compatible original and translated factors over a finite horizon. -/
def centeredBound {F : Type*} (H d : ℕ) (E : ℕ → F → F → ℝ) (z : F) : Prop :=
  ∃ B C : ℝ, 1 ≤ B ∧ 1 ≤ C ∧ ∀ h < H, ∃ X W : F → EuclideanSpace ℝ (Fin d),
    factors (E h) X W B C ∧ recenter W z z = 0 ∧
      factors (E h) X (recenter W z) B (2*C)

theorem factors_relax {F : Type*} {d : ℕ} {E : F → F → ℝ}
    {X W : F → EuclideanSpace ℝ (Fin d)} {B C B' C' : ℝ}
    (hf : factors E X W B C) (hb : B ≤ B') (hc : C ≤ C') :
    factors E X W B' C' := by
  obtain ⟨hx,hw,hu,hv,he⟩ := hf
  exact ⟨hx.trans hb,hw.trans hc,fun f => (hu f).trans hb,fun g => (hv g).trans hc,he⟩

theorem uniform_factors {F : Type*} {H d : ℕ} {E : ℕ → F → F → ℝ}
    (hr : rankBound H d E) :
    ∃ B C : ℝ, 1 ≤ B ∧ 1 ≤ C ∧ ∀ h < H, ∃ X W : F → EuclideanSpace ℝ (Fin d),
      factors (E h) X W B C := by
  induction H with
  | zero => exact ⟨1,1,le_rfl,le_rfl,fun h hh => (Nat.not_lt_zero h hh).elim⟩
  | succ H ih =>
    obtain ⟨B,C,hb,hc,hs⟩ := ih (fun h hh => hr h (Nat.lt_succ_of_lt hh))
    obtain ⟨X,W,D,G,ht⟩ := hr H (Nat.lt_succ_self H)
    refine ⟨max B D,max C G,hb.trans (le_max_left _ _),hc.trans (le_max_left _ _),?_⟩
    intro h hh
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hh) with rfl|hl
    · exact ⟨X,W,factors_relax ht (le_max_right _ _) (le_max_right _ _)⟩
    · obtain ⟨U,V,hu⟩ := hs h hl
      exact ⟨U,V,factors_relax hu (le_max_left _ _) (le_max_left _ _)⟩

theorem shift_factors {F : Type*} {d : ℕ} {E : F → F → ℝ}
    {X W : F → EuclideanSpace ℝ (Fin d)} {B C : ℝ} (z : F)
    (hf : factors E X W B C) (hz : ∀ f, E f z = 0) :
    recenter W z z = 0 ∧ factors E X (recenter W z) B (2*C) := by
  obtain ⟨hb,hc,hx,hw,he⟩ := hf
  have hp : 0 ≤ C := zero_le_one.trans hc
  refine ⟨sub_self _,hb,?_,hx,?_,?_⟩
  · rw [two_mul]
    exact hc.trans (le_add_of_nonneg_right hp)
  · intro g
    rw [recenter,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hw g) (hw z))
  · intro f g
    rw [recenter,inner_sub_right,← he,← he,hz,sub_zero]

theorem center_rank :
  ∀ {F : Type*} (H d : ℕ) (E : ℕ → F → F → ℝ) (z : F),
    rankBound H d E → (∀ h < H, ∀ f, E h f z = 0) → centeredBound H d E z := by
  intro F H d E z hr hz
  obtain ⟨B,C,hb,hc,hs⟩ := uniform_factors hr
  refine ⟨B,C,hb,hc,?_⟩
  intro h hh
  obtain ⟨X,W,hf⟩ := hs h hh
  exact ⟨X,W,hf,shift_factors z hf (hz h hh)⟩

end BanditRLProof.RL.BellmanRank

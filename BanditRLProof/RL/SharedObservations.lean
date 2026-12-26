import BanditRLProof.RL.EpisodeProjection
import BanditRLProof.RL.FreshProjection

/-!
Agarwal et al., June 27, 2026. After Corollary 8.8, p. 101. Shared Q episodes.
A single conditional product of full episodes supplies the required Q
batch at every active date.
-/

open MeasureTheory ProbabilityTheory Preorder BanditRLProof.StageControl
open scoped ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- Read one date across all episodes. Inactive requests default to the first coordinate. -/
def readBatch {Ω Z : Type*} {H m : ℕ} (hh : 0 < H)
    (D : Ω → Fin m → Fin H → Z) (h : ℕ) : Ω → Fin m → Z :=
  fun ω i => D ω i (if j : h < H then ⟨h,j⟩ else ⟨0,hh⟩)

theorem shared_observations :
  ∀ {S A Ω Y : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace Ω] [MeasurableSpace Y] {H m : ℕ}
    (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ] (hh : 0 < H)
    (P : Measure Ω) [IsProbabilityMeasure P] (past : Ω → Y)
    (D : Ω → Fin m → Fin H → (S × A) × S)
    (π : Y → ℕ → S → A) (hp : ∀ y h, Measurable (π y h)),
    freshBatch P past D (fun y => episodeLaw M μ H (π y) (hp y)) →
    ∀ h < H, freshBatch P past (readBatch hh D h)
      (fun y => observationLaw M μ h (π y) (π y)) := by
  intro S A Ω Y _ _ _ _ H m M μ _ hh P _ past D π hp hf h hi
  let j : Fin H := ⟨h,hi⟩
  have hs := fresh_projection P past D (fun y => episodeLaw M μ H (π y) (hp y))
    (fun z => z j) (fun y => (episode_projection M μ H (π y) (hp y)).1) hf (measurable_pi_apply j)
  have he : (fun y => (episodeLaw M μ H (π y) (hp y)).map (fun z => z j)) =
      (fun y => observationLaw M μ h (π y) (π y)) :=
    funext fun y => (episode_projection M μ H (π y) (hp y)).2 j
  rw [he] at hs
  unfold readBatch
  simp only [dif_pos hi]
  exact hs

end BanditRLProof.RL.BellmanRank

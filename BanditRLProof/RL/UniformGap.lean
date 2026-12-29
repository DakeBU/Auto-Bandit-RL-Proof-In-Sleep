import Mathlib.Data.ENNReal.Real
import Mathlib.Tactic.Linarith

/-!
Agarwal et al., June 27, 2026. Lemma A.14, p. 193. Maxima must be attained state by state.
Clipping is a separate contraction and requires no maximizer.
-/

open scoped ENNReal

noncomputable section

namespace BanditRLProof.RL.Covering

/-- Supremum of pointwise absolute differences, with infinity allowed. -/
def uniformGap {S : Type*} (f g : S → ℝ) : ℝ≥0∞ :=
  ⨆ s, ENNReal.ofReal |f s - g s|

theorem uniform_contractions :
  ∀ {S A : Type*} (g h : A → S → ℝ) (G H : S → ℝ),
    ((∀ s, IsGreatest (Set.range (fun a => g a s)) (G s)) →
     (∀ s, IsGreatest (Set.range (fun a => h a s)) (H s)) →
      uniformGap G H ≤ ⨆ a, uniformGap (g a) (h a)) ∧
    (∀ M : ℝ, 0 < M →
      uniformGap (fun s => min M (max 0 (G s))) (fun s => min M (max 0 (H s))) ≤ uniformGap G H) := by
  intro S A g h G H
  constructor
  · intro hg hh
    refine iSup_le fun s => ?_
    obtain ⟨a,ha⟩ := (hg s).1
    obtain ⟨b,hb⟩ := (hh s).1
    rcases le_total (G s) (H s) with le|le
    · refine le_trans ?_ (le_iSup (fun i => uniformGap (g i) (h i)) b)
      refine le_trans ?_ (le_iSup (fun t => ENNReal.ofReal |g b t - h b t|) s)
      apply ENNReal.ofReal_le_ofReal
      rw [abs_of_nonpos (sub_nonpos.mpr le)]
      exact le_trans (by linarith only [hb,(hg s).2 (Set.mem_range_self b)])
        (neg_le_abs (g b s - h b s))
    · refine le_trans ?_ (le_iSup (fun i => uniformGap (g i) (h i)) a)
      refine le_trans ?_ (le_iSup (fun t => ENNReal.ofReal |g a t - h a t|) s)
      apply ENNReal.ofReal_le_ofReal
      rw [abs_of_nonneg (sub_nonneg.mpr le)]
      exact le_trans (by linarith only [ha,(hh s).2 (Set.mem_range_self a)])
        (le_abs_self (g a s - h a s))
  · intro M _
    apply iSup_mono
    intro s
    apply ENNReal.ofReal_le_ofReal
    exact (abs_min_sub_min_le_max _ _ _ _).trans
      (max_le (by simp) ((abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) le_rfl)))

end BanditRLProof.RL.Covering

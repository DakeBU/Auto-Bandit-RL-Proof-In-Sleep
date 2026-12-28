import BanditRLProof.RL.StoppedRisk
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 5, auxiliary analysis for Theorem 5.5, pp. 67–68.
Choose an action of largest absolute value and stop testing at the first boundary hit.
-/

open MeasureTheory Filter Topology
noncomputable section
namespace BanditRLProof.RL.FixedPrior

def rawBalance (b : ℝ) (r : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => stoppedAdd b (rawBalance b r i) (r i)

def scalarAction (a l h b s : ℝ) : ℝ :=
  if |s| < b then a else if 0 < a*s then h else l

theorem compact_actions (D : Set ℝ) (hd : D.Nonempty) (hc : IsCompact D) :
    ∃ a ∈ D, ∃ l ∈ D, ∃ h ∈ D, ∀ y ∈ D, |y| ≤ |a| ∧ l ≤ y ∧ y ≤ h := by
  obtain ⟨a,ha,hA⟩ := hc.exists_isMaxOn hd (continuous_abs.continuousOn)
  obtain ⟨l,hl,hL⟩ := hc.exists_isMinOn hd (continuous_id.continuousOn)
  obtain ⟨h,hh,hH⟩ := hc.exists_isMaxOn hd (continuous_id.continuousOn)
  exact ⟨a,ha,l,hl,h,hh,fun y hy => ⟨hA hy,hL hy,hH hy⟩⟩

theorem active_choice (a l h b s : ℝ) (ht : |s| < b) :
    scalarAction a l h b s = a := by
  exact if_pos ht

theorem admissible_choice (D : Set ℝ) (a l h b s : ℝ)
    (ha : a ∈ D) (hl : l ∈ D) (hh : h ∈ D) :
    scalarAction a l h b s ∈ D := by
  unfold scalarAction
  split_ifs <;> assumption

theorem balance_prefix (b : ℝ) (r q : ℕ → ℝ) (i : ℕ) (hp : ∀ t < i, r t = q t) :
    rawBalance b r i = rawBalance b q i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [rawBalance,rawBalance,ih (fun t ht => hp t (by omega)),hp i (by omega)]

theorem observed_choice (a l h b : ℝ) (r q : ℕ → ℝ) (i : ℕ) (hp : ∀ t < i, r t = q t) :
    scalarAction a l h b (rawBalance b r i) = scalarAction a l h b (rawBalance b q i) := by
  rw [balance_prefix b r q i hp]

end BanditRLProof.RL.FixedPrior

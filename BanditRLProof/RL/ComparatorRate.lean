import BanditRLProof.RL.WidthExponent
import BanditRLProof.RL.EnergyProduct
import BanditRLProof.RL.SelectionPenalty
import BanditRLProof.RL.ComparatorError

/-!
Agarwal et al., June 27, 2026. Theorem 8.6, p. 107. Retain both bounds on the same
absolute error sum for use in the policy comparison.
-/

open BanditRLProof.RL.LinUCB

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem comparator_rate :
  ∀ {G : Type*} (H d : ℕ) (B C ε : ℝ) (e : ℕ → ℕ → G → ℝ)
    (E : ℕ → G → G → ℝ) (f : ℕ → G),
    0 < H → 0 < d → 1 ≤ B → 1 ≤ C → 0 < ε →
    let T := rankRounds H d B C ε
    let L := rankLog H d B C ε
    let r := ε * Real.sqrt ((d:ℝ) * (H:ℝ)^3 * L)
    (∀ h < H, ∃ X W : G → EuclideanSpace ℝ (Fin d), factors (E h) X W B C) →
    accurate H T ε e E f → (∀ t < T, f t ∈ survivors H (Real.sqrt T * ε) e t) →
    ∃ t < T, diagonalSum H E (f t) ≤ 7*r ∧ diagonalSum H E (f t) + 2*H*ε ≤ 9*r := by
  intro G H d B C ε e E f hh hd hb hc he T L r hf ha hs
  let l := rankRidge B C ε
  let D := Real.exp (logAverage H d T l B) - 1
  obtain ⟨_,hL,hl,hc'⟩ := rank_scale H d B C ε hh hd hb hc he
  have ht : 0 < T := (rank_rounds H d B C ε hh hd hb hc he).1
  obtain ⟨h0,_,_,hD⟩ := width_exponent H d B C ε hh hd hb hc he
  have hp : 0 ≤ D := sub_nonneg.mpr (Real.one_le_exp_iff.mpr h0)
  have hu := (energy_product H d T l C ε L D ht he hl.le hc' hp hD).2
  obtain ⟨t,ht',hu'⟩ := comparator_error H T d l ε B C e E f ht hd hl hf ha hs
  have hg : 0 ≤ diagonalSum H E (f t) := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  exact ⟨t,ht',selection_penalty H d ε L _ hh hd he hL
    ((pow_le_pow_left₀ hg hu' 2).trans hu)⟩

end BanditRLProof.RL.BellmanRank

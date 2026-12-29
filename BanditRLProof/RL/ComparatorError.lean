import BanditRLProof.RL.SurvivorEnergy
import BanditRLProof.RL.SimultaneousWidths
import BanditRLProof.RL.WeightedResidual
import BanditRLProof.RL.RecommendedRound

/-!
Agarwal et al., June 27, 2026. Theorem 8.6, pp. 106–107. Combine the two Gram estimates
for the true sum of absolute errors compared with the selected policy.
-/

open Matrix BanditRLProof.OFUL BanditRLProof.RL.LinUCB
open scoped RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem comparator_error :
  ∀ {G : Type*} (H T d : ℕ) (l ε B C : ℝ) (e : ℕ → ℕ → G → ℝ)
    (E : ℕ → G → G → ℝ) (f : ℕ → G),
    0 < T → 0 < d → 0 < l →
    (∀ h < H, ∃ X W : G → EuclideanSpace ℝ (Fin d), factors (E h) X W B C) →
    accurate H T ε e E f → (∀ t < T, f t ∈ survivors H (Real.sqrt T * ε) e t) →
    ∃ t < T, diagonalSum H E (f t) ≤
      H * Real.sqrt (l*C^2 + 4*T*ε^2) * Real.sqrt (Real.exp (logAverage H d T l B) - 1) := by
  intro G H T d l ε B C e E f ht hd hl hf ha hs
  choose! X W hw using hf
  let x := fun h i => X h (f i)
  have hx (h : ℕ) (hh : h < H) (i : ℕ) (_ : i < T) : ‖x h i‖ ≤ B :=
    (hw h hh).2.2.1 (f i)
  obtain ⟨t,ht',_,hd'⟩ := simultaneous_widths H T l B x ht hd hl hx
  refine ⟨t,ht',?_⟩
  let U := l*C^2 + 4*T*ε^2
  let D := Real.exp (logAverage H d T l B) - 1
  have bd (h : ℕ) (hh : h ∈ Finset.range H) :
      |E h (f t) (f t)| ≤ Real.sqrt U * Real.sqrt D := by
    have hj := Finset.mem_range.mp hh
    have hp := survivor_energy H T l ε B C e E f hl ha t ht'.le (f t) (hs t ht')
      h hj (X h) (W h) (hw h hj)
    rw [(hw h hj).2.2.2.2]
    exact (weighted_residual l U D (x h) (W h (f t)) t hl hp (hd' h hj)).2
  simpa only [diagonalSum,Finset.card_range,nsmul_eq_mul,mul_assoc,U,D] using
    Finset.sum_le_card_nsmul (Finset.range H) (fun h => |E h (f t) (f t)|) _ bd

end BanditRLProof.RL.BellmanRank

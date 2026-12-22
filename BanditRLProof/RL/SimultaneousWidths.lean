import BanditRLProof.RL.CommonRound
import BanditRLProof.RL.StagePotential

/-!
Agarwal et al., June 27, 2026. Equation (8.5), p. 106. Control every stage width at the
same round using a sum of nonnegative logarithms.
-/

open Matrix BanditRLProof.OFUL BanditRLProof.RL.LinUCB
open scoped RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- The sum of stage log determinant budgets divided by the number of rounds. -/
def logAverage (H d T : ℕ) (l B : ℝ) : ℝ :=
  H * logCost d T l B / T

theorem simultaneous_widths :
  ∀ {d : ℕ} (H T : ℕ) (l B : ℝ) (x : ℕ → ℕ → EuclideanSpace ℝ (Fin d)),
    0 < T → 0 < d → 0 < l → (∀ h < H, ∀ t < T, ‖x h t‖ ≤ B) →
    let a := logAverage H d T l B
    let w := fun t h => widthAt l (fun i => (x h i).ofLp) t
    ∃ t < T, (∑ h ∈ Finset.range H, Real.log (1 + (w t h)^2)) ≤ a ∧
      ∀ h < H, (w t h)^2 ≤ Real.exp a - 1 := by
  intro d H T l B x ht hd hl hb a w
  let u := fun t h => Real.log (1 + (w t h)^2)
  have hu (h : ℕ) (hh : h < H) : ∑ t ∈ Finset.range T, u t h ≤ logCost d T l B := by
    obtain ⟨he,hb'⟩ := stage_potential l B (x h) T hd hl (hb h hh)
    exact he.le.trans hb'
  obtain ⟨t,ht',hs⟩ := common_round H T _ u ht hu
  refine ⟨t,ht',hs,?_⟩
  intro h hh
  have hp (i : ℕ) (_ : i ∈ Finset.range H) : 0 ≤ u t i :=
    Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg _))
  have ha : Real.log (1 + (w t h)^2) ≤ a :=
    (Finset.single_le_sum hp (Finset.mem_range.mpr hh)).trans hs
  exact le_sub_iff_add_le.mpr (by rw [add_comm]; exact (Real.log_le_iff_le_exp (by positivity)).mp ha)

end BanditRLProof.RL.BellmanRank

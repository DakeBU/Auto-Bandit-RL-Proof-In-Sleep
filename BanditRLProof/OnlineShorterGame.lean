import BanditRLProof.OnlineScalarValue
import Mathlib.Tactic

/-!
Independent scalar comparison inspired by Orabona, arXiv 1912.13213v10, pp. 56–59.
Shorten the game by extending each legal gradient path by zeros.
-/

open Filter Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine
open scoped Topology
noncomputable section
namespace BanditRL.OnlineLower

theorem cost_zero_extension (P : LinearPolicy (E := ℝ)) (g : ℕ → ℝ) (u : ℝ)
    (m n : ℕ) (hm : m ≤ n) :
    linearCost P (fun i => if i < m then g i else 0) u n = linearCost P g u m := by
  rw [real_regret_sum, real_regret_sum]
  refine Eq.trans (sum_subset (s₁ := range m) (range_mono hm) ?_).symm ?_
  · intro t _ ht
    simp only [mem_range] at ht
    simp only [if_neg ht, zero_mul]
  · apply sum_congr rfl
    intro t ht
    have ht' := mem_range.mp ht
    have hrun : linearRun P (fun i => if i < m then g i else 0) t = linearRun P g t := by
      unfold linearRun
      congr 1
      funext i
      exact if_pos (lt_trans i.isLt ht')
    rw [hrun, if_pos ht']

theorem restrict_ceiling (m n : ℕ) (hm : m ≤ n) (U L ε η : ℝ) (hL : 0 ≤ L) (he : ε ≤ η) :
    scalarCeilings n U L ε ⊆ scalarCeilings m U L η := by
  rintro b ⟨P,hP⟩
  refine ⟨P,?_⟩
  intro g hg
  have hz : ∀ i < n, ‖if i < m then g i else (0:ℝ)‖ ≤ L := by
    intro i _
    split_ifs with hi
    · exact hg i hi
    · simpa only [norm_zero] using hL
  obtain ⟨h₀,hb⟩ := hP (fun i => if i < m then g i else 0) hz
  refine ⟨?_,fun u hu => ?_⟩
  · rw [← cost_zero_extension P g 0 m n hm]
    exact h₀.trans he
  · rw [← cost_zero_extension P g u m n hm]
    exact hb u hu

theorem scalar_ceiling_nonneg (n : ℕ) (U L ε : ℝ) (hU : 0 ≤ U) (hL : 0 ≤ L)
    (b : ℝ) (hb : b ∈ scalarCeilings n U L ε) : 0 ≤ b := by
  obtain ⟨P,hP⟩ := hb
  have hz := (hP (fun _ => 0) (fun _ _ => by simpa only [norm_zero] using hL)).2 U (abs_of_nonneg hU)
  simpa [real_regret_sum] using hz

theorem shorter_value_bounds (m n : ℕ) (hm : m ≤ n) (hn : 1 < n)
    (U L ε η : ℝ) (hU : 0 < U) (hL : 0 < L) (he : 0 < ε) (hle : ε ≤ η) :
    scalarValue m U L η ≤ scalarValue n U L ε ∧ scalarValue n U L ε ≤ tunedRate n U L ε := by
  have feasible := ceiling_attainable n hn U L ε hU hL he
  have lower : ∀ t : ℕ, ∀ e : ℝ, BddBelow (scalarCeilings t U L e) :=
    fun t e => ⟨0,fun b hb => scalar_ceiling_nonneg t U L e hU.le hL.le b hb⟩
  refine ⟨le_csInf ⟨_,feasible⟩ ?_,csInf_le (lower n ε) feasible⟩
  intro b hb
  exact csInf_le (lower m η) (restrict_ceiling m n hm U L ε η hL.le hle hb)

end BanditRL.OnlineLower

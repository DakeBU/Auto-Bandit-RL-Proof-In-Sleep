import BanditRLProof.OnlineDualLosses

/-!
Francesco Orabona, arXiv 1912.13213v10, Exercise 5.1, p. 59. See Theorem 5.1, pp. 50–51.
Opposite endpoints give a regret bound for a comparator of prescribed norm.
-/

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine BanditRL.OnlineLearning
open scoped NNReal
noncomputable section
namespace BanditRL.OnlineLower

theorem normed_antipodes {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (U : ℝ) (hU : 0 < U) :
    ∃ v : E, ‖v‖ = U ∧ v ≠ -v ∧ ‖v - -v‖ = 2*U := by
  obtain ⟨v,hv⟩ := exists_norm_eq E hU.le
  have hd : ‖v - -v‖ = 2*U := by
    rw [sub_neg_eq_add,← two_smul ℝ v,norm_smul,hv]
    norm_num
  have hp : 0 < ‖v - -v‖ := by rw [hd]; positivity
  exact ⟨v,hv,sub_ne_zero.mp (norm_ne_zero_iff.mp hp.ne'),hd⟩

theorem fixed_size_dual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (A : (t : ℕ) → (Fin t → (E →L[ℝ] ℝ)) → E) (U L : ℝ) (hU : 0 < U) (hL : 0 ≤ L) (n : ℕ) :
    ∃ g : ℕ → E →L[ℝ] ℝ, (∀ t < n, ‖g t‖ = L) ∧ ∃ y : E, ‖y‖ = U ∧
      Real.sqrt 2 * U * L * Real.sqrt (n:ℝ) / 2 ≤ comparatorRegret (fun t x => g t x) (dualPlay A g) y n := by
  obtain ⟨v,hv,hne,hd⟩ := normed_antipodes (E := E) U hU
  obtain ⟨g,hg,y,hy,hw⟩ := dual_endpoint_witness A v (-v) hne L hL n
  rw [hd] at hw
  refine ⟨g,hg,y,?_,?_⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl <;> simp [hv]
  · convert hw using 1
    ring

end BanditRL.OnlineLower

import BanditRLProof.OnlineIndependentShuffle

/-!
Francesco Orabona, arXiv 1912.13213v10, Remark 3.11 (partial), printed p. 29, PDF p. 41.
Two predictions of the Chapter 1 learner give positive empirical excess under either traversal. This finite example also has the same excess with replacement and proves no rate separation.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineLearning

noncomputable section
namespace BanditRL.OnlineSampling

def binaryOrder (σ : Equiv.Perm (Fin 2)) (t : ℕ) : ℝ :=
  if h : t < 2 then (σ ⟨t,h⟩).val else 0

theorem empirical_gap (σ : Equiv.Perm (Fin 2)) :
    let y := binaryOrder σ
    let A := (∑ t ∈ range 2, meanPredict y t) / 2
    let F := fun u : ℝ => (∑ t ∈ range 2, (u - y t)^2) / 2
    A ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ u, F (1/2) ≤ F u) ∧
      F A = F (1/2) + 1/16 ∧
      (∑ t ∈ range 2, (meanPredict y t - y t)^2) -
      (∑ t ∈ range 2, ((1:ℝ)/2 - y t)^2) ≤ 4 + 4 * Real.log 2 := by
  intro y A F
  have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have hy : y 0 = 0 ∧ y 1 = 1 ∨ y 0 = 1 ∧ y 1 = 0 := by
    have h : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) := by
      generalize σ 0 = i, σ 1 = j at *
      fin_cases i <;> fin_cases j <;> simp_all
    have h0 : y 0 = (σ 0).val := rfl
    have h1 : y 1 = (σ 1).val := rfl
    rcases h with ⟨a,b⟩ | ⟨a,b⟩ <;> simp [h0, h1, a, b]
  have hm : empiricalMean y 2 = 1/2 := by
    rcases hy with ⟨a,b⟩ | ⟨a,b⟩ <;> norm_num [empiricalMean, sum_range_succ, a, b]
  have hi : ∀ t < 2, y t ∈ Set.Icc (0:ℝ) 1 := by
    intro t ht
    interval_cases t <;> rcases hy with ⟨a,b⟩ | ⟨a,b⟩ <;> norm_num [a,b]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hy with ⟨a,b⟩ | ⟨a,b⟩ <;>
      norm_num [A, sum_range_succ, meanPredict, empiricalMean, a]
  · intro u
    have h := empiricalMean_minimizes y 2 (by decide) u
    rw [hm] at h
    exact div_le_div_of_nonneg_right h (by norm_num)
  · rcases hy with ⟨a,b⟩ | ⟨a,b⟩ <;>
      norm_num [A, F, sum_range_succ, meanPredict, empiricalMean, a, b]
  · simpa only [hm, Nat.cast_ofNat] using theorem_1_3 y 2 (by decide) hi

end BanditRL.OnlineSampling

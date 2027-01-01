import BanditRLProof.OnlineScaledPrior

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, p. 88.
Bound the initial divergence and one quadratic penalty at every expert vertex.
-/

open Finset BanditRL.OnlineGamma BanditRL.OnlineBregman

noncomputable section

namespace BanditRL.OnlineEntropy

theorem scale_vertex_formula {d : ℕ} (c x : Fin d → ℝ) (j : Fin d)
    (hx : ∀ i, 0 < x i) :
    divergence (weightedEntropy c) (massSimplexVertex 1 j) x =
      c j * Real.log (1 / x j) + (∑ i, c i * x i) - c j := by
  rw [(scale_formula c _ _ (KLBoundary.vertex_mass j).1 hx).2]
  have he (i : Fin d) :
      c i * (massSimplexVertex 1 j i * Real.log (massSimplexVertex 1 j i / x i) -
        massSimplexVertex 1 j i + x i) =
      (if i = j then c i * Real.log (1 / x i) - c i else 0) + c i * x i := by
    by_cases h : i = j
    · subst i
      simp [massSimplexVertex]
      ring
    · simp [massSimplexVertex,h]
  simp_rw [he]
  rw [sum_add_distrib]
  simp
  ring

theorem scale_seed_divergence {d : ℕ} {c : Fin d → ℝ} (m : Fin d)
    (hc : ∀ i, 0 < c i) (hm : ∀ i, c m ≤ c i) (j : Fin d) :
    divergence (weightedEntropy c) (massSimplexVertex 1 j) (scaleSeed c m) ≤
      c j * (1 + Real.log ((∑ k, c k) / c m)) := by
  obtain ⟨_,hb,_⟩ := scale_seed_valid m hc hm
  have hx (i) := (hb i).1.trans_le (hb i).2
  rw [scale_vertex_formula c _ j hx]
  have he : 1 / scaleSeed c m j ≤ (∑ i, c i) / c m := by
    simpa only [one_div,inv_div] using one_div_le_one_div_of_le (hb j).1 (hb j).2
  have hl := Real.log_le_log (one_div_pos.mpr (hx j)) he
  linarith only [mul_le_mul_of_nonneg_left hl (hc j).le,hm j,scale_seed_cost m hc hm]

theorem scale_vertex_square {d : ℕ} {c g : Fin d → ℝ} (j : Fin d)
    (hc : ∀ i, 0 < c i) (hg : ∀ i, |g i| ≤ c i) :
    (∑ i, massSimplexVertex 1 j i * g i ^ 2 / c i) ≤ c j := by
  have he : (∑ i, massSimplexVertex 1 j i * g i ^ 2 / c i) = g j ^ 2 / c j := by
    rw [sum_eq_single j]
    · simp [massSimplexVertex]
    · intro i _ hi
      simp [massSimplexVertex,hi]
    · simp
  rw [he,div_le_iff₀ (hc j)]
  have h := pow_le_pow_left₀ (abs_nonneg (g j)) (hg j) 2
  rw [sq_abs] at h
  exact h.trans_eq (pow_two _)

end BanditRL.OnlineEntropy

import BanditRLProof

open BanditRL.OnlineKT BanditRL.OnlineConvex BanditRL.OnlineLearning
namespace Tests.OnlineKTOCOCanary
noncomputable section

-- The slope after the second round deliberately violates the bound.
private def slopes (i : ℕ) : ℝ := if i < 2 then -2 else 7

example (a b : ℕ → ℝ) (h : a 0 = b 0) :
    ktPredict 2 2 a 1 = ktPredict 2 2 b 1 := by
  exact ktPredict_past _ _ _ _ _ (by intro i hi; interval_cases i; exact h)

private theorem played (t : ℕ) (ht : t < 2) : ktPredict 2 2 slopes t = (t : ℝ) := by
  interval_cases t <;> norm_num [ktPredict, ktPrefix, ktWealth, slopes, Finset.sum_range_succ]

example :
    comparatorRegret (fun _ x => 2 * |x - 3|) (ktPredict 2 2 slopes) 3 2 = 10 ∧
    10 ≤ 3 * 2 * Real.sqrt (2 * 2 * Real.log (1 + Real.exp 1 * 3 * 2 / 2)) + 2 * 2 := by
  let f : ℕ → ℝ → ℝ := fun _ x => 2 * |x - 3|
  have hsup (t : ℕ) (ht : t < 2) :
      slopes t ∈ SourceSubdifferential (fun x => (f t x : EReal)) (ktPredict 2 2 slopes t) := by
    intro y
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    change f t (ktPredict 2 2 slopes t) + (y - ktPredict 2 2 slopes t) * slopes t ≤ f t y
    rw [played t ht, show slopes t = -2 by simp [slopes, ht]]
    dsimp [f]
    have hle : (t : ℝ) - 3 ≤ 0 := by
      have h : (t : ℝ) < 2 := by exact_mod_cast ht
      linarith
    rw [abs_of_nonpos hle]
    linarith [neg_le_abs (y - 3)]
  have bound := ktPredict_regret 2 2 (by norm_num) (by norm_num) f slopes 2 (by decide)
    hsup (by intro t ht; norm_num [slopes, ht]) 3
  have actual : comparatorRegret f (ktPredict 2 2 slopes) 3 2 = 10 := by
    norm_num [comparatorRegret, f, Finset.sum_range_succ, played 0 (by decide), played 1 (by decide)]
  refine ⟨actual, ?_⟩
  rw [actual] at bound
  norm_num at bound ⊢
  exact bound

-- A global Lipschitz hypothesis would exclude this loss. The selected support is zero.
example :
    ∀ u : ℝ, comparatorRegret (fun _ x => x^2) (ktPredict 1 1 (fun _ => 0)) u 1 ≤
      |u| * 1 * Real.sqrt (2 * (1 : ℕ) * Real.log (1 + Real.exp 1 * |u| * (1 : ℕ) / 1)) + 1 * 1 := by
  apply ktPredict_regret 1 1 (by norm_num) (by norm_num) _ _ 1 (by decide)
  · intro t ht y
    interval_cases t
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    simpa [ktPredict, ktPrefix] using sq_nonneg y
  · intro t _
    norm_num

-- The comparator zero removes the square-root contribution, even for nonunit L.
example (ε L : ℝ) (he : 0 < ε) (hl : 0 < L) (loss : ℕ → ℝ → ℝ)
    (g : ℕ → ℝ) (T : ℕ) (ht : 1 ≤ T)
    (hs : ∀ t < T, g t ∈ SourceSubdifferential
      (fun x => (loss t x : EReal)) (ktPredict ε L g t))
    (hb : ∀ t < T, |g t| ≤ L) :
    comparatorRegret loss (ktPredict ε L g) 0 T ≤ ε * L := by
  simpa using ktPredict_regret ε L he hl loss g T ht hs hb 0

end
end Tests.OnlineKTOCOCanary

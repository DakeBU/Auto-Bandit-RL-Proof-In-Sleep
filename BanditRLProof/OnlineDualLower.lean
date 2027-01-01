import BanditRLProof.OnlineDualEndpoints

/-!
Francesco Orabona, arXiv 1912.13213v10, Exercise 5.2, p. 59. See Theorem 5.1, pp. 50–51.
Take a diameter pair and retain the original feasible actions under an arbitrary norm.
-/

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine BanditRL.OnlineLearning
open scoped NNReal
noncomputable section
namespace BanditRL.OnlineLower

theorem dual_compact_witness {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Set E) (hc : IsCompact V) (hv : V.Nonempty) (hd : 0 < Metric.diam V)
    (A : (t : ℕ) → (Fin t → (E →L[ℝ] ℝ)) → E) (L : ℝ) (hL : 0 ≤ L) (n : ℕ) :
    ∃ g : ℕ → E →L[ℝ] ℝ, (∀ t < n, ‖g t‖ = L) ∧ ∃ y ∈ V,
      Real.sqrt 2 * L * Metric.diam V * Real.sqrt (n:ℝ) / 4 ≤
        comparatorRegret (fun t x => g t x) (dualPlay A g) y n := by
  obtain ⟨⟨v,u⟩,⟨hv',hu⟩,hm⟩ :=
    (hc.prod hc).exists_isMaxOn (hv.prod hv) (continuous_fst.dist continuous_snd).continuousOn
  have he : ‖v-u‖ = Metric.diam V := by
    rw [← dist_eq_norm]
    exact le_antisymm (Metric.dist_le_diam_of_mem hc.isBounded hv' hu)
      (Metric.diam_le_of_forall_dist_le dist_nonneg fun a ha b hb =>
        hm (show (a,b) ∈ V ×ˢ V from ⟨ha,hb⟩))
  have hne : v ≠ u := sub_ne_zero.mp (norm_ne_zero_iff.mp (hd.trans_eq he.symm).ne')
  obtain ⟨g,hg,y,hy,hw⟩ := dual_endpoint_witness A v u hne L hL n
  rw [he] at hw
  refine ⟨g,hg,y,?_,hw⟩
  exact (show ({v,u} : Set E) ⊆ V from Set.insert_subset hv' (Set.singleton_subset_iff.mpr hu)) hy

theorem problem_5_2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Set E) (hv : V.Nonempty) (hb : Bornology.IsBounded V)
    (hc : IsClosed V ∧ Convex ℝ V) (hd : 0 < Metric.diam V)
    (A : (t : ℕ) → (Fin t → (E →L[ℝ] ℝ)) → E) (ha : ∀ t p, A t p ∈ V)
    (L : ℝ) (hL : 0 ≤ L) (n : ℕ) (_hn : 0 < n) :
    ∃ g : ℕ → E →L[ℝ] ℝ, (∀ t < n, ‖g t‖ ≤ L ∧ dualPlay A g t ∈ V) ∧
      ∃ y ∈ V, Real.sqrt 2 * L * Metric.diam V * Real.sqrt (n:ℝ) / 4 ≤
        comparatorRegret (fun t x => g t x) (dualPlay A g) y n := by
  have hk := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hc.1,hb⟩
  obtain ⟨g,hg,y,hy,hw⟩ := dual_compact_witness V hk hv hd A L hL n
  exact ⟨g,fun t ht => ⟨(hg t ht).le,ha t _⟩,y,hy,hw⟩

end BanditRL.OnlineLower

import BanditRLProof.OnlineDualPlay

/-!
Francesco Orabona, arXiv 1912.13213v10, Exercise 5.2, p. 59. See Theorem 5.1, pp. 50–51.
Separate two points by a norm-one functional and apply the scalar sign argument.
-/

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine BanditRL.OnlineLearning
open scoped NNReal
noncomputable section
namespace BanditRL.OnlineLower

theorem dual_separated_points {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v u : E) (hne : v ≠ u) :
    ∃ φ : E →L[ℝ] ℝ, ‖φ‖ = 1 ∧ φ v - φ u = ‖v-u‖ := by
  obtain ⟨φ,ho,hv⟩ := exists_dual_vector ℝ (v-u) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  exact ⟨φ,ho,by simpa only [map_sub] using hv⟩

theorem dual_projected_witness {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : (t : ℕ) → (Fin t → (E →L[ℝ] ℝ)) → E) (φ : E →L[ℝ] ℝ) (v u : E)
    (hp : φ v - φ u = ‖v-u‖) (L : ℝ) (hL : 0 ≤ L) (n : ℕ) :
    ∃ G : ℕ → ℝ, (∀ t < n, ‖G t‖ = L) ∧ ∃ y ∈ ({v,u} : Set E),
      Real.sqrt 2 * L * ‖v-u‖ * Real.sqrt (n:ℝ) / 4 ≤
        linearCost (dualScalar A φ) G (φ y) n := by
  have hd : ‖φ v - φ u‖ = ‖v-u‖ := by
    rw [hp,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  have hz : inner ℝ (1:ℝ) (φ v - φ u) = ‖φ v - φ u‖ := by
    rw [hd, hp]
    change ‖v-u‖ * 1 = ‖v-u‖
    exact mul_one _
  obtain ⟨w,s,hs,hw⟩ :=
    sign_endpoint_witness (dualScalar A φ) 1 L (φ v) (φ u) hz hL n
  rw [hd] at hw
  refine ⟨signTape (1:ℝ) L w,sign_tape_norm 1 L (by simp) hL n w,?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
  rcases hs with rfl|rfl
  · exact ⟨v,by simp,hw⟩
  · exact ⟨u,by simp,hw⟩

theorem dual_endpoint_witness {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : (t : ℕ) → (Fin t → (E →L[ℝ] ℝ)) → E) (v u : E) (hne : v ≠ u)
    (L : ℝ) (hL : 0 ≤ L) (n : ℕ) :
    ∃ g : ℕ → E →L[ℝ] ℝ, (∀ t < n, ‖g t‖ = L) ∧ ∃ y ∈ ({v,u} : Set E),
      Real.sqrt 2 * L * ‖v-u‖ * Real.sqrt (n:ℝ) / 4 ≤
        comparatorRegret (fun t x => g t x) (dualPlay A g) y n := by
  obtain ⟨φ,ho,hp⟩ := dual_separated_points v u hne
  obtain ⟨G,hG,y,hy,hw⟩ := dual_projected_witness A φ v u hp L hL n
  rw [dual_scalar_cost] at hw
  exact ⟨fun t => G t • φ,dual_scalar_norm φ ho G L n hG,y,hy,hw⟩

end BanditRL.OnlineLower

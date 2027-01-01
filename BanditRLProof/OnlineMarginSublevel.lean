import BanditRLProof.OnlineMarginSplit

/-!
Francesco Orabona, arXiv 1912.13213v10, Example 3.5 and Problem 3.1, pp. 26 and 33.
Attainment of the summed logistic loss on any finite score subspace containing no nonzero nonnegative vector. A lower floor on all coordinates bounds the norm on this subspace.
-/

open Finset
open scoped Classical

noncomputable section
namespace BanditRL.OnlineTraining

def marginLoss {N : ℕ} (q : Fin N → ℝ) : ℝ :=
  ∑ i, Real.log (1 + Real.exp (-q i))

theorem bounded_floor {N : ℕ} (S : Submodule ℝ (Fin N → ℝ))
    (hs : ∀ v ∈ S, (∀ i, 0 ≤ v i) → v = 0)
    (M : ℝ) (hm : 0 ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q ∈ S, (∀ i, -M ≤ q i) → ‖q‖ ≤ B := by
  let K := Metric.sphere (0 : Fin N → ℝ) 1 ∩ (S : Set (Fin N → ℝ))
  let bad := fun q : Fin N → ℝ => ∑ i, max (-q i) 0
  have pos (q) (hq : q ∈ K) : 0 < bad q := by
    have hn : ‖q‖ = 1 := by simpa using hq.1
    have h : ¬ ∀ i, 0 ≤ q i := by
      intro hp
      rw [hs q hq.2 hp, norm_zero] at hn
      exact zero_ne_one hn
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact (lt_max_of_lt_left (neg_pos.mpr hi)).trans_le
      (single_le_sum (f := fun j => max (-q j) 0) (fun _ _ => le_max_right _ _) (mem_univ i))
  have uniform : ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ K, δ ≤ bad q := by
    by_cases h : K.Nonempty
    · have hc : IsCompact K :=
        (isCompact_sphere _ _).inter_right S.closed_of_finiteDimensional
      have hf : Continuous bad := by unfold bad; fun_prop
      obtain ⟨q,hq,hmin⟩ := hc.exists_isMinOn h hf.continuousOn
      exact ⟨bad q,pos q hq,fun _ h' => hmin h'⟩
    · exact ⟨1,one_pos,fun q hq => (h ⟨q,hq⟩).elim⟩
  obtain ⟨δ,hδ,hd⟩ := uniform
  refine ⟨N * M / δ, by positivity, ?_⟩
  intro q hq hf
  by_cases h0 : q = 0
  · rw [h0, norm_zero]
    positivity
  have hp := norm_pos_iff.mpr h0
  have hk : ‖q‖⁻¹ • q ∈ K := by
    refine ⟨?_, S.smul_mem _ hq⟩
    simp [norm_smul, hp.ne']
  have hsum : bad (‖q‖⁻¹ • q) ≤ ∑ _i : Fin N, M / ‖q‖ := by
    apply sum_le_sum
    intro i _
    simp only [Pi.smul_apply,smul_eq_mul,inv_mul_eq_div,← neg_div]
    exact max_le (div_le_div_of_nonneg_right (neg_le.mp (hf i)) hp.le) (by positivity)
  have h := (hd _ hk).trans hsum
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc] at h
  rw [le_div_iff₀ hp, mul_comm] at h
  exact (le_div_iff₀ hδ).mpr h

theorem level_floor {N : ℕ} (q : Fin N → ℝ) (i : Fin N) :
    -marginLoss q ≤ q i := by
  have low : -q i ≤ Real.log (1 + Real.exp (-q i)) := by
    have h := Real.log_le_log (Real.exp_pos (-q i)) (le_add_of_nonneg_left zero_le_one)
    rwa [Real.log_exp] at h
  exact neg_le.mpr (low.trans (single_le_sum (f := fun j => Real.log (1 + Real.exp (-q j)))
    (fun _ _ => Real.log_nonneg (le_add_of_nonneg_right (Real.exp_pos _).le)) (mem_univ i)))

theorem attain_margin {N : ℕ} (S : Submodule ℝ (Fin N → ℝ))
    (hs : ∀ v ∈ S, (∀ i, 0 ≤ v i) → v = 0) :
    ∃ q ∈ S, ∀ p ∈ S, marginLoss q ≤ marginLoss p := by
  have hn : 0 ≤ marginLoss (0 : Fin N → ℝ) :=
    sum_nonneg (fun _ _ => Real.log_nonneg (le_add_of_nonneg_right (Real.exp_pos _).le))
  obtain ⟨B,hb,hB⟩ := bounded_floor S hs _ hn
  have hK := (isCompact_closedBall (0 : Fin N → ℝ) B).inter_right S.closed_of_finiteDimensional
  have hz : (0 : Fin N → ℝ) ∈ Metric.closedBall 0 B ∩ (S : Set (Fin N → ℝ)) :=
    ⟨Metric.mem_closedBall_self hb, S.zero_mem⟩
  have hc : Continuous (@marginLoss N) := by
    unfold marginLoss
    fun_prop (disch := intros; positivity)
  obtain ⟨q,hq,hmin⟩ := hK.exists_isMinOn ⟨0,hz⟩ hc.continuousOn
  refine ⟨q,hq.2,fun p hp => ?_⟩
  rcases le_total (marginLoss 0) (marginLoss p) with h|h
  · exact (hmin hz).trans h
  · refine hmin ⟨?_,hp⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hB p hp (fun i => (neg_le_neg h).trans (level_floor p i))

end BanditRL.OnlineTraining

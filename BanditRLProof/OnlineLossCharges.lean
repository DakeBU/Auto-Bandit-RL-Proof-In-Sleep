import BanditRLProof.OnlineLossBoundary

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 4.7, Corollary 4.8, Definition 4.26 and Problem 4.3, pp. 37–38, 43–45, 49.
Sum a truncated harmonic prefix and a charge for the full played cost. Absorb the signed regret in the latter term.
-/

open Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineGradientDescent (unitInterval)
open BanditRL.OnlineSmallLoss
open scoped NNReal
noncomputable section
namespace BanditRL.OnlineSubgradientPolicy

theorem early_harmonic_cost (μ s : ℝ) (hm : 0 < μ) (hs : 0 ≤ s) (G M : ℝ) (hM : 0 ≤ M) (T : ℕ) :
    (∑ t ∈ range T, if t < ⌊lossBoundary μ s M⌋₊ then G^2 / (2*μ*((t:ℝ)+1)) else 0) ≤
      G^2/(2*μ) * (1 + Real.log (lossBoundary μ s M)) := by
  let B := lossBoundary μ s M
  let N := ⌊B⌋₊
  have hb : 1 ≤ B := loss_boundary_one μ s hm hs M hM
  have hpos : 0 < N := Nat.floor_pos.mpr hb
  have hle : (N : ℝ) ≤ B := Nat.floor_le (by linarith : 0 ≤ B)
  rw [← Finset.sum_filter]
  have sub : (range T).filter (fun t => t < ⌊lossBoundary μ s M⌋₊) ⊆ range N :=
    fun i hi => mem_range.mpr (mem_filter.mp hi).2
  apply le_trans (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => by positivity))
  calc
    _ = (∑ i ∈ range N, G^2 / (∑ _j ∈ range (i+1), μ)) / 2 := by
      rw [Finset.sum_div]
      apply sum_congr rfl
      intro i _
      rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      rw [div_div]
      congr 1
      ring
    _ ≤ G^2/(2*μ) * (1 + Real.log N) :=
      harmonic_cost μ G hm N (fun _ => G) (fun _ _ => le_rfl)
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_right (Real.log_le_log (by positivity) hle) _) (by positivity)

theorem split_harmonic_cost (μ s : ℝ) (hm : 0 < μ) (hs : 0 ≤ s) (G M : ℝ) (hM : 0 ≤ M)
    (T : ℕ) (c z : ℕ → ℝ) (hz : ∀ t < T, 0 ≤ z t)
    (hg : ∀ t < T, c t ^ 2 ≤ G^2) (he : ∀ t < T, c t ^ 2 ≤ 2*s*z t) :
    (∑ t ∈ range T, c t ^ 2 / (2*μ*((t:ℝ)+1))) ≤
      G^2/(2*μ) * (1 + Real.log (lossBoundary μ s M)) + (∑ t ∈ range T, z t) / (2*(1+M)) := by
  have v := sum_le_sum (s := range T) fun i hi =>
    two_loss_charges μ s hm hs G M hM i (c i) (z i) (hz i (mem_range.mp hi))
      (he i (mem_range.mp hi)) (hg i (mem_range.mp hi))
  rw [sum_add_distrib, ← Finset.sum_div] at v
  exact v.trans (add_le_add_left (early_harmonic_cost μ s hm hs G M hM T) _)

theorem absorb_played_charge (A M R : ℝ) (ha : 0 ≤ A) (hM : 0 ≤ M)
    (h : R ≤ A + (R+M)/(2*(1+M))) :
    R ≤ 2*A + 1 := by
  by_cases hR : 0 ≤ R
  · have h₁ : (R+M)/(2*(1+M)) ≤ (R+1)/2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg hR hM]
    linarith only [h,h₁]
  · linarith

end BanditRL.OnlineSubgradientPolicy

import BanditRLProof.RL.EpisodePrefix

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 112–114.
A deterministic two-term bound for the finite-episode approximation. Its two contributions are separate and both vanish for a fixed admissible discount.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace BanditRLProof.PolicyGradient

theorem episode_inner_bound {X : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : X → ℝ) (γ : ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1) (hg : 0 ≤ γ) (hl : γ < 1)
    (w : X → E) (M : ℝ) (hM : 0 ≤ M) (hw : ∀ x, ‖w x‖ ≤ M) (T : ℕ) (ω : ℕ → X) :
    ‖(∑ t ∈ range T, γ ^ t • (futurePay r γ t ω • w (ω t))) - episodeVector r γ w T ω‖ ≤
      (T:ℝ) * (γ ^ T * M / (1 - γ)) := by
  rw [episode_difference r γ hr hg hl w T ω,norm_smul]
  have h := pathReturn_bounds hr hg hl (fun j => ω (T+j))
  change futurePay r γ T ω ∈ Set.Icc 0 ((1-γ)⁻¹) at h
  have h0 := pow_nonneg hg T
  rw [Real.norm_of_nonneg (mul_nonneg h0 h.1)]
  have hs : ‖∑ t ∈ range T, w (ω t)‖ ≤ (T:ℝ) * M := by
    apply (norm_sum_le _ _).trans
    simpa only [Finset.sum_const,card_range,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := range T) (fun t _ => hw (ω t)))
  calc
    _ ≤ γ^T * futurePay r γ T ω * (T * M) :=
      mul_le_mul_of_nonneg_left hs (mul_nonneg h0 h.1)
    _ ≤ γ^T * (1-γ)⁻¹ * (T * M) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.2 h0)
        (mul_nonneg (Nat.cast_nonneg T) hM)
    _ = _ := by ring

theorem episode_path_bound {X : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (r : X → ℝ) (γ : ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1) (hg : 0 ≤ γ) (hl : γ < 1)
    (w : X → E) (M : ℝ) (hM : 0 ≤ M) (hw : ∀ x, ‖w x‖ ≤ M) (T : ℕ) (ω : ℕ → X) :
    ‖(∑' t : ℕ, γ ^ t • (futurePay r γ t ω • w (ω t))) - episodeVector r γ w T ω‖ ≤
      γ ^ T * M / (1 - γ)^2 + (T:ℝ) * (γ ^ T * M / (1 - γ)) := by
  let v := fun t => futurePay r γ t ω • w (ω t)
  have hp := sub_pos.mpr hl
  have hv (t) : ‖v t‖ ≤ M / (1-γ) := by
    have h := pathReturn_bounds hr hg hl (fun j => ω (t+j))
    change futurePay r γ t ω ∈ Set.Icc 0 ((1-γ)⁻¹) at h
    unfold v
    rw [norm_smul,Real.norm_of_nonneg h.1]
    simpa only [div_eq_mul_inv,mul_comm M] using
      (mul_le_mul h.2 (hw (ω t)) (norm_nonneg _) (inv_nonneg.mpr hp.le))
  have htail := (outer_remainder γ _ hg hl (div_nonneg hM hp.le) v hv).2 T
  have hinner := episode_inner_bound r γ hr hg hl w M hM hw T ω
  have he : γ ^ T * (M / (1-γ)) / (1-γ) = γ ^ T * M / (1-γ)^2 := by
    simp only [div_eq_mul_inv, ← inv_pow]
    ring
  rw [he] at htail
  have hd := dist_triangle (∑' t, γ ^ t • v t) (∑ t ∈ range T, γ ^ t • v t)
    (episodeVector r γ w T ω)
  simp only [dist_eq_norm] at hd
  exact hd.trans (add_le_add htail hinner)

theorem episode_decay (γ M : ℝ) (hg : 0 ≤ γ) (hl : γ < 1) :
    Tendsto (fun T : ℕ => γ ^ T * M / (1 - γ)^2 + (T:ℝ) * (γ ^ T * M / (1 - γ))) atTop (𝓝 0) := by
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hg hl
  have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 hg hl
  have h := ((h0.mul_const M).div_const ((1-γ)^2)).add ((h1.mul_const M).div_const (1-γ))
  simpa only [pow_one,mul_assoc,mul_div_assoc,zero_mul,zero_div,zero_add] using h

end BanditRLProof.PolicyGradient

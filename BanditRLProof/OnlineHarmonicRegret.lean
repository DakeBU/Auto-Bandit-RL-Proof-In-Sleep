import BanditRLProof.OnlineCurvedRegret

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 4.7, Corollary 4.8 and Remark 4.9, pp. 19–20, 34–35 and 37–38.
Corollary 4.8. An open set of finite Lipschitz values bounds every global support on the carrier. The harmonic bound only needs the norms along the played path.
-/

open Set Finset BanditRL.OnlineConvex
open scoped NNReal
noncomputable section
namespace BanditRL.OnlineSubgradientPolicy

theorem support_open {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (f : E → EReal) (L : ℝ≥0)
    (ho : ∃ U, IsOpen U ∧ V.carrier ⊆ U ∧ SourceLipschitzOn f U L)
    (x : E) (hx : x ∈ V.carrier) (g : E) (hg : g ∈ SourceSubdifferential f x) :
    ‖g‖ ≤ (L : ℝ) := by
  obtain ⟨U,hU,hV,hL⟩ := ho
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds (hV hx))
  apply subgradient_norm_le_lipschitz_ball f x r hr L ?_ ?_ g hg
  · exact fun y hy => hL.1 y (hrU hy)
  · apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    simpa only [Real.dist_eq,dist_eq_norm] using hL.2 y (hrU hy) z (hrU hz)

theorem harmonic_cost (μ G : ℝ) (hm : 0 < μ) (T : ℕ) (c : ℕ → ℝ)
    (hb : ∀ t < T, c t ^ 2 ≤ G ^ 2) :
    (∑ t ∈ range T, c t ^ 2 / (∑ _i ∈ range (t+1), μ)) / 2 ≤
      G^2 / (2*μ) * (1 + Real.log T) := by
  calc
    _ ≤ (∑ t ∈ range T, G^2 / (2*μ) * ((↑(t+1) : ℝ)⁻¹)) := by
      rw [Finset.sum_div]
      apply sum_le_sum
      intro i hi
      rw [sum_const,card_range,nsmul_eq_mul]
      have hp : 0 < (↑(i+1) : ℝ) := by positivity
      apply (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (hb i (mem_range.mp hi)) (mul_pos hp hm).le) (by norm_num : (0:ℝ) ≤ 2)).trans
      apply le_of_eq
      ring
    _ = G^2 / (2*μ) * (harmonic T : ℝ) := by
      rw [← mul_sum,harmonic,Rat.cast_sum]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log T) (by positivity)

theorem bounded_regret {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (μ : ℝ) (hm : 0 < μ)
    (loss : ℕ → E → EReal) (x₁ : E) (p : SupportPolicy (E := E))
    (T : ℕ) (hx : x₁ ∈ V.carrier)
    (hl : ∀ t < T, BanditRL.OnlineSubgradientDescent.SubdifferentiableOn V (loss t))
    (hc : ∀ t < T, curvature (loss t) V.carrier μ)
    (hg : LegalFeedback V (curvedStep (fun _ => μ)) loss x₁ p T)
    (G : ℝ) (hb : ∀ t < T, ‖selected V (curvedStep (fun _ => μ)) loss x₁ p t‖ ≤ G)
    (u : E) (hu : u ∈ V.carrier) :
    regret V (curvedStep (fun _ => μ)) loss x₁ p u T ≤
      G^2 / (2*μ) * (1 + Real.log T) := by
  have h := theorem_4_7 V (fun _ => μ) loss x₁ p T hx hl (fun _ _ => hm) hc hg u hu
  apply h.trans
  refine harmonic_cost μ G hm T (fun t => ‖selected V (curvedStep (fun _ => μ)) loss x₁ p t‖) ?_
  exact fun t ht => pow_le_pow_left₀ (norm_nonneg _) (hb t ht) 2

end BanditRL.OnlineSubgradientPolicy

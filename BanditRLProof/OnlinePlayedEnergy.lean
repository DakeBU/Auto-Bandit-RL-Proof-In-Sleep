import BanditRLProof.OnlineSmallImplicit

/-!
Francesco Orabona, arXiv 1912.13213v10, Lemma 4.29 and Theorem 4.30, pp. 19–20, 40 and 43–45.
Sum the squared norms selected by the actual projected procedure. Apply the verified regret part of Theorem 4.14 to obtain the implicit estimate in terms of the learner's own cumulative loss.
-/

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineAdaptiveOSD
noncomputable section
namespace BanditRL.OnlineSmallLoss

theorem played_energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (D : ℝ) (s : ℝ) (hs : 0 ≤ s)
    (loss : ℕ → E → EReal) (x₁ : E) (p : SupportPolicy (E := E))
    (hx : x₁ ∈ V.carrier) (T : ℕ)
    (hn : ∀ t < T, ∀ y, 0 ≤ loss t y)
    (hf : ∀ t < T, SelfBoundedOn (fun z => ‖z‖) (loss t) V.carrier s)
    (hg : LegalFeedback V (Real.sqrt 2 / 2) D loss x₁ p T) :
    energy V (Real.sqrt 2 / 2) D loss x₁ p T ≤
      2*s*(∑ t ∈ range T, (loss t (output V (Real.sqrt 2 / 2) D loss x₁ p t)).toReal) := by
  rw [energy_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro t ht
  have lt := Finset.mem_range.mp ht
  exact self_energy _ _ _ (hf t lt) hs (hn t lt) _
    (output_mem V _ D loss x₁ p hx t) _ (hg t lt)

theorem implicit_played {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (D : ℝ) (hD : 0 ≤ D) (s : ℝ) (hs : 0 ≤ s)
    (loss : ℕ → E → EReal) (x₁ : E) (p : SupportPolicy (E := E))
    (hx : x₁ ∈ V.carrier) (T : ℕ)
    (hc : ∀ t < T, IsConvexExtended (loss t))
    (hn : ∀ t < T, ∀ y, 0 ≤ loss t y)
    (hf : ∀ t < T, SelfBoundedOn (fun z => ‖z‖) (loss t) V.carrier s)
    (hg : LegalFeedback V (Real.sqrt 2 / 2) D loss x₁ p T)
    (hd : ∀ x ∈ V.carrier, ∀ y ∈ V.carrier, ‖x - y‖ ≤ D)
    (u : E) (hu : u ∈ V.carrier) :
    regret V (Real.sqrt 2 / 2) D loss x₁ p u T ≤
      2*D*Real.sqrt (s*(∑ t ∈ range T, (loss t (output V (Real.sqrt 2 / 2) D loss x₁ p t)).toReal)) := by
  have hdif : ∀ t < T, BanditRL.OnlineSubgradientDescent.SubdifferentiableOn V (loss t) :=
    fun t ht => ⟨(hf t ht).2.1,(hf t ht).2.2.2.1⟩
  have hr := source_theorem4_14 V D hD loss x₁ p hx T hc hdif hg hd u hu
  have he := played_energy V D s hs loss x₁ p hx T hn hf hg
  refine hr.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2))) hD).trans_eq ?_)
  rw [show ∀ y : ℝ, 2*(2*s*y) = 2^2*(s*y) by intro y; ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by norm_num)]
  ring

end BanditRL.OnlineSmallLoss

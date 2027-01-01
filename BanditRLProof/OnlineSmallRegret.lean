import BanditRLProof.OnlinePlayedEnergy

/-!
Francesco Orabona, arXiv 1912.13213v10, Lemma 4.29 and Theorem 4.30, pp. 19–20, 40 and 43–45.
Apply the implicit scalar estimate to cumulative costs along one run and to any fixed comparator. Obtain a horizon-independent bound if a single comparator pays zero every round.
-/

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineAdaptiveOSD
noncomputable section
namespace BanditRL.OnlineSmallLoss

theorem adaptive_small_loss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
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
      4*s*D^2 + 2*D*Real.sqrt (s*(∑ t ∈ range T, (loss t u).toReal)) := by
  have hi := implicit_played V D hD s hs loss x₁ p hx T hc hn hf hg hd u hu
  unfold regret at hi ⊢
  rw [Finset.sum_sub_distrib] at hi ⊢
  exact implicit_regret D s _ _ hD hs
    (Finset.sum_nonneg fun t ht => EReal.toReal_nonneg (hn t (Finset.mem_range.mp ht) _))
    (Finset.sum_nonneg fun t ht => EReal.toReal_nonneg (hn t (Finset.mem_range.mp ht) _)) hi

theorem adaptive_zero_loss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (D : ℝ) (hD : 0 ≤ D) (s : ℝ) (hs : 0 ≤ s)
    (loss : ℕ → E → EReal) (x₁ : E) (p : SupportPolicy (E := E))
    (hx : x₁ ∈ V.carrier) (T : ℕ)
    (hc : ∀ t < T, IsConvexExtended (loss t))
    (hn : ∀ t < T, ∀ y, 0 ≤ loss t y)
    (hf : ∀ t < T, SelfBoundedOn (fun z => ‖z‖) (loss t) V.carrier s)
    (hg : LegalFeedback V (Real.sqrt 2 / 2) D loss x₁ p T)
    (hd : ∀ x ∈ V.carrier, ∀ y ∈ V.carrier, ‖x - y‖ ≤ D)
    (u : E) (hu : u ∈ V.carrier) (hz : ∀ t < T, loss t u = 0) :
    (∑ t ∈ range T, (loss t (output V (Real.sqrt 2 / 2) D loss x₁ p t)).toReal) ≤ 4*s*D^2 := by
  have h := adaptive_small_loss V D hD s hs loss x₁ p hx T hc hn hf hg hd u hu
  have z : (∑ t ∈ range T, (loss t u).toReal) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro t ht
    rw [hz t (Finset.mem_range.mp ht), EReal.toReal_zero]
  unfold regret at h
  rw [Finset.sum_sub_distrib,z] at h
  simpa using h

end BanditRL.OnlineSmallLoss

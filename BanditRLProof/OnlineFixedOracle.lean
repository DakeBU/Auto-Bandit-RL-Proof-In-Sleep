import BanditRLProof.OnlineOracleCap

/-!
Francesco Orabona, arXiv 1912.13213v10, Section 4.2.3 on p. 44, pp. 43–45.
One zero-cost comparator suffices for a horizon-free bound. Tuning with a known positive comparator loss gives the two branches of the printed maximum.
-/

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineSubgradientPolicy
noncomputable section
namespace BanditRL.OnlineSmallLoss

theorem fixed_zero_loss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (η : ℝ) (hη : 0 < η) (s : ℝ) (hs : 0 ≤ s)
    (loss : ℕ → E → EReal) (x₁ : E) (p : SupportPolicy (E := E))
    (hx : x₁ ∈ V.carrier) (T : ℕ) (hn : ∀ t < T, ∀ y, 0 ≤ loss t y)
    (hf : ∀ t < T, SelfBoundedOn (fun z => ‖z‖) (loss t) V.carrier s)
    (hg : LegalFeedback V (fun _ => η) loss x₁ p T)
    (u : E) (hu : u ∈ V.carrier) (hr : η * s ≤ 1 / 2)
    (hz : ∀ t < T, loss t u = 0) :
    (∑ t ∈ range T, (loss t (output V (fun _ => η) loss x₁ p t)).toReal) ≤ ‖u - x₁‖ ^ 2 / η := by
  have h := fixed_half V η hη s hs loss x₁ p hx T hn hf hg u hu hr
  have hU : (∑ t ∈ range T, (loss t u).toReal) = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [hz t (mem_range.mp ht), EReal.toReal_zero]
  rw [regret, Finset.sum_sub_distrib, hU, sub_zero, mul_zero, zero_add] at h
  exact h

theorem fixed_oracle_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (s α : ℝ) (hs : 0 < s) (ha : 0 < α)
    (loss : ℕ → E → EReal) (x₁ : E) (p : SupportPolicy (E := E))
    (hx : x₁ ∈ V.carrier) (T : ℕ) (hn : ∀ t < T, ∀ y, 0 ≤ loss t y)
    (hf : ∀ t < T, SelfBoundedOn (fun z => ‖z‖) (loss t) V.carrier s)
    (u : E) (hu : u ∈ V.carrier)
    (hg : LegalFeedback V (fun _ => fixedOracle s (∑ t ∈ range T, (loss t u).toReal) α) loss x₁ p T) :
    regret V (fun _ => fixedOracle s (∑ t ∈ range T, (loss t u).toReal) α) loss x₁ p u T ≤
      max ((‖u - x₁‖ ^ 2 / α + α) * Real.sqrt (2 * s * (∑ t ∈ range T, (loss t u).toReal)))
        (2 * s * (‖u - x₁‖ ^ 2 + α^2)) := by
  have hl : 0 ≤ ∑ t ∈ range T, (loss t u).toReal :=
    Finset.sum_nonneg fun t ht => EReal.toReal_nonneg (hn t (mem_range.mp ht) u)
  obtain ⟨he, hr⟩ := oracle_feasible _ _ _ hs hl ha
  exact (fixed_half V _ he s hs.le loss x₁ p hx T hn hf hg u hu hr).trans
    (oracle_envelope _ _ _ _ hs hl ha)

end BanditRL.OnlineSmallLoss

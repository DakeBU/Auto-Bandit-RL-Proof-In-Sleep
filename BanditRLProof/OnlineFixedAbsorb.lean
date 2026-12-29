import BanditRLProof.OnlineFixedPlayed

/-!
Francesco Orabona, arXiv 1912.13213v10, Section 4.2.3 on p. 44, pp. 43–45.
Move the played cost to the left only with a positive denominator. A product at most one half bounds the reciprocal factor by two.
-/

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineSubgradientPolicy
noncomputable section
namespace BanditRL.OnlineSmallLoss

theorem absorb_played (X U A r : ℝ) (hr : r < 1) (h : X - U ≤ A + r * X) :
    X - U ≤ r / (1 - r) * U + A / (1 - r) := by
  have hp := sub_pos.mpr hr
  rw [div_mul_eq_mul_div, ← add_div]
  apply (le_div_iff₀ hp).mpr
  linarith

theorem half_played (X U A r : ℝ) (hu : 0 ≤ U) (ha : 0 ≤ A) (hr : 0 ≤ r)
    (hh : r ≤ 1 / 2) (h : X - U ≤ A + r * X) :
    X - U ≤ 2 * r * U + 2 * A := by
  have hp : 0 < 1 - r := by linarith
  have hk := absorb_played X U A r (by linarith) h
  refine hk.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ hu) ?_)
  · apply (div_le_iff₀ hp).mpr
    nlinarith [mul_nonneg hr (sub_nonneg.mpr hh)]
  · apply (div_le_iff₀ hp).mpr
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hh)]

theorem fixed_absorbed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (η : ℝ) (hη : 0 < η) (s : ℝ) (hs : 0 ≤ s)
    (loss : ℕ → E → EReal) (x₁ : E) (p : SupportPolicy (E := E))
    (hx : x₁ ∈ V.carrier) (T : ℕ) (hn : ∀ t < T, ∀ y, 0 ≤ loss t y)
    (hf : ∀ t < T, SelfBoundedOn (fun z => ‖z‖) (loss t) V.carrier s)
    (hg : LegalFeedback V (fun _ => η) loss x₁ p T)
    (u : E) (hu : u ∈ V.carrier) (hr : η * s < 1) :
    regret V (fun _ => η) loss x₁ p u T ≤
      η * s / (1 - η * s) * (∑ t ∈ range T, (loss t u).toReal) +
        ‖u - x₁‖ ^ 2 / (2 * η * (1 - η * s)) := by
  have h := fixed_implicit V η hη s hs loss x₁ p hx T hn hf hg u hu
  rw [regret, Finset.sum_sub_distrib] at h ⊢
  have ha := absorb_played _ _ _ _ hr h
  rw [div_div] at ha
  exact ha

theorem fixed_half {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (η : ℝ) (hη : 0 < η) (s : ℝ) (hs : 0 ≤ s)
    (loss : ℕ → E → EReal) (x₁ : E) (p : SupportPolicy (E := E))
    (hx : x₁ ∈ V.carrier) (T : ℕ) (hn : ∀ t < T, ∀ y, 0 ≤ loss t y)
    (hf : ∀ t < T, SelfBoundedOn (fun z => ‖z‖) (loss t) V.carrier s)
    (hg : LegalFeedback V (fun _ => η) loss x₁ p T)
    (u : E) (hu : u ∈ V.carrier) (hr : η * s ≤ 1 / 2) :
    regret V (fun _ => η) loss x₁ p u T ≤
      2 * η * s * (∑ t ∈ range T, (loss t u).toReal) + ‖u - x₁‖ ^ 2 / η := by
  have h := fixed_implicit V η hη s hs loss x₁ p hx T hn hf hg u hu
  rw [regret, Finset.sum_sub_distrib] at h ⊢
  have hn' : 0 ≤ ∑ t ∈ range T, (loss t u).toReal :=
    Finset.sum_nonneg fun t ht => EReal.toReal_nonneg (hn t (mem_range.mp ht) u)
  refine (half_played _ _ _ _ hn' (by positivity) (by positivity) hr h).trans_eq ?_
  field_simp

end BanditRL.OnlineSmallLoss

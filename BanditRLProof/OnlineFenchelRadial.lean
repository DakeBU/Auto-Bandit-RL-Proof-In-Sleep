import BanditRLProof.OnlineDualSize
import BanditRLProof.OnlineFenchelShape

/-!
Orabona, arXiv 1912.13213v10, Lemma 6.24, p. 72. Positive dimension is explicit. The scalar function can be
everywhere positive infinity. No maximizing scalar is assumed.
-/

open BanditRL.OnlineLearning.GroupNorm

noncomputable section

namespace BanditRL.OnlineConvex

theorem radial_conjugate :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] (f : ℝ → EReal), (∀ t, f t ≠ ⊥) → (∀ t, f t = f (-t)) →
    ∀ u : E, fenchelConjugate (fun x : E => f ‖x‖) u = fenchelConjugate f ‖u‖ := by
  intro E inst ip fd hn f _ he u
  have hp : normLaw (fun x : E => ‖x‖) :=
    ⟨norm_nonneg,fun _ => norm_eq_zero,fun a x => norm_smul a x,norm_add_le⟩
  have pair (t : ℝ) : inner ℝ ‖u‖ t = ‖u‖ * t := RCLike.inner_apply' ‖u‖ t
  apply le_antisymm
  · refine iSup_le (fun x => ?_)
    refine le_trans ?_ (le_iSup (fun t => (inner ℝ ‖u‖ t : EReal) - f t) ‖x‖)
    apply EReal.sub_le_sub _ le_rfl
    rw [EReal.coe_le_coe_iff,pair]
    exact real_inner_le_norm _ _
  · refine iSup_le (fun t => ?_)
    obtain ⟨v,hv,h⟩ := (prescribed_radius hp u |t| (abs_nonneg t)).mpr (.inr hn)
    change ‖v‖ = |t| at hv
    rw [euclidean_dual,hv] at h
    have hft : f |t| = f t := by
      rcases le_total 0 t with ht|ht
      · rw [abs_of_nonneg ht]
      · rw [abs_of_nonpos ht,← he t]
    refine le_trans ?_ (le_iSup (fun x : E => (inner ℝ u x : EReal) - f ‖x‖) v)
    rw [hv,hft,pair,h]
    exact EReal.sub_le_sub (EReal.coe_le_coe_iff.mpr
      (mul_le_mul_of_nonneg_left (le_abs_self t) (norm_nonneg u))) le_rfl

end BanditRL.OnlineConvex

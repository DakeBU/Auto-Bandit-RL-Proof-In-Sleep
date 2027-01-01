import BanditRLProof.OnlineSelfEnergy
import BanditRLProof.OnlineSubgradientPolicy
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Section 4.2.3 on p. 44, pp. 43–45.
Sum the squared supports paid by the actual fixed-step policy. Feed them into the projected regret bound with the distance to the comparator.
-/

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineSubgradientPolicy
noncomputable section
namespace BanditRL.OnlineSmallLoss

theorem fixed_play_energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (η : ℝ) (s : ℝ) (hs : 0 ≤ s)
    (loss : ℕ → E → EReal) (x₁ : E) (p : SupportPolicy (E := E))
    (hx : x₁ ∈ V.carrier) (T : ℕ) (hn : ∀ t < T, ∀ y, 0 ≤ loss t y)
    (hf : ∀ t < T, SelfBoundedOn (fun z => ‖z‖) (loss t) V.carrier s)
    (hg : LegalFeedback V (fun _ => η) loss x₁ p T) :
    (∑ t ∈ range T, ‖selected V (fun _ => η) loss x₁ p t‖ ^ 2) ≤
      2 * s * (∑ t ∈ range T, (loss t (output V (fun _ => η) loss x₁ p t)).toReal) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro t ht
  have lt := Finset.mem_range.mp ht
  exact self_energy _ _ _ (hf t lt) hs (hn t lt) _
    (output_mem V _ loss x₁ p hx t) _ (hg t lt)

theorem fixed_implicit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (η : ℝ) (hη : 0 < η) (s : ℝ) (hs : 0 ≤ s)
    (loss : ℕ → E → EReal) (x₁ : E) (p : SupportPolicy (E := E))
    (hx : x₁ ∈ V.carrier) (T : ℕ) (hn : ∀ t < T, ∀ y, 0 ≤ loss t y)
    (hf : ∀ t < T, SelfBoundedOn (fun z => ‖z‖) (loss t) V.carrier s)
    (hg : LegalFeedback V (fun _ => η) loss x₁ p T)
    (u : E) (hu : u ∈ V.carrier) :
    regret V (fun _ => η) loss x₁ p u T ≤
      ‖u - x₁‖ ^ 2 / (2 * η) + η * s * (∑ t ∈ range T, (loss t (output V (fun _ => η) loss x₁ p t)).toReal) := by
  have hd : ∀ t < T, BanditRL.OnlineSubgradientDescent.SubdifferentiableOn V (loss t) :=
    fun t ht => ⟨(hf t ht).2.1, (hf t ht).2.2.2.1⟩
  have he := fixed_play_energy V η s hs loss x₁ p hx T hn hf hg
  refine (regret_fixed_coarse V η hη loss x₁ p hx T hd hg u hu).trans ?_
  rw [norm_sub_rev u x₁]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ η / 2)).trans_eq
    (by ring))

end BanditRL.OnlineSmallLoss

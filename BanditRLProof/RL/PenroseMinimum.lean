import BanditRLProof.RL.PenrosePair

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 125–126.
When the equation is consistent, decompose the squared length of any solution and identify the unique minimum.
-/

open Set
open scoped InnerProductSpace
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem penrose_solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F G : E →ₗ[ℝ] E) (h : PenrosePair F G) (y x : E) (hx : F x = y) :
    F (G y) = y ∧ ‖x‖^2 = ‖G y‖^2 + ‖x - G y‖^2 := by
  have hg : F (G y) = y := by rw [← hx, h.1]
  refine ⟨hg, ?_⟩
  have hk := penrose_kernel F G h y (x - G y) (by rw [map_sub, hx, hg, sub_self])
  have hs := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (G y) (x - G y) hk
  rw [show G y + (x - G y) = x by abel] at hs
  simpa only [pow_two] using hs

theorem penrose_minimum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F G : E →ₗ[ℝ] E) (h : PenrosePair F G) (y x : E) (hx : F x = y) :
    ‖G y‖ ≤ ‖x‖ ∧ (‖G y‖ = ‖x‖ ↔ x = G y) := by
  have hs := (penrose_solution F G h y x hx).2
  refine ⟨by nlinarith [sq_nonneg ‖x - G y‖, norm_nonneg x, norm_nonneg (G y)], ?_⟩
  constructor
  · intro he
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [he] at hs
    nlinarith
  · intro he
    rw [he]

end BanditRLProof.PolicyGradient

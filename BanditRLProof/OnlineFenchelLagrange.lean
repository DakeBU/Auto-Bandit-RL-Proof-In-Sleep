import BanditRLProof.OnlineFenchelShape
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
Orabona, arXiv 1912.13213v10, Remark 6.25, pp. 72–73. Compute the infimum for fixed multipliers with both offsets.
No feasibility, attainment or strong duality assumption is needed.
-/

noncomputable section

namespace BanditRL.OnlineConvex

theorem fixed_lagrange_infimum :
  ∀ {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (f : E → EReal), (∀ x, f x ≠ ⊥) →
    ∀ (A : E →L[ℝ] F) (C : E →L[ℝ] G) (b l : F) (d v : G),
      (⨅ x, f x + (inner ℝ l (A x - b) : EReal) + (inner ℝ v (C x - d) : EReal)) =
      ((-inner ℝ b l - inner ℝ d v : ℝ) : EReal) -
        fenchelConjugate f (-(ContinuousLinearMap.adjoint A l) - ContinuousLinearMap.adjoint C v) := by
  intro E F G nE iE dE nF iF dF nG iG dG f hf A C b l d v
  let K := -inner ℝ b l - inner ℝ d v
  let w := -(ContinuousLinearMap.adjoint A l) - ContinuousLinearMap.adjoint C v
  let L := fun x => f x + (inner ℝ l (A x - b) : EReal) + (inner ℝ v (C x - d) : EReal)
  have caps (r : ℝ) : (r : EReal) ≤ ⨅ x, L x ↔
      (r : EReal) ≤ (K : EReal) - fenchelConjugate f w := by
    have swap (t : EReal) : (r : EReal) ≤ (K : EReal) - t ↔ t ≤ ((K-r : ℝ) : EReal) := by
      cases t with
      | top => simp only [EReal.sub_top,le_bot_iff,top_le_iff,EReal.coe_ne_top,EReal.coe_ne_bot]
      | bot => simp [EReal.sub_bot (EReal.coe_ne_bot K)]
      | coe t =>
        rw [← EReal.coe_sub,EReal.coe_le_coe_iff,EReal.coe_le_coe_iff]
        constructor <;> intro h <;> linarith
    rw [le_iInf_iff,swap,fenchel_cap]
    apply forall_congr'
    intro x
    dsimp only [K,w,L]
    cases hx : f x with
    | bot => exact ((hf x) hx).elim
    | top => rw [EReal.top_add_coe,EReal.top_add_coe]; simp
    | coe z =>
      rw [← EReal.coe_add,← EReal.coe_add,EReal.coe_le_coe_iff,EReal.coe_le_coe_iff,
        inner_sub_left,inner_neg_left,inner_sub_right,inner_sub_right,
        ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left,
        real_inner_comm b l,real_inner_comm d v]
      constructor <;> intro h <;> linarith
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨r,hr,hr'⟩ := EReal.exists_between_coe_real hlt
    exact hr.not_ge ((caps r).mp hr'.le)
  · by_contra! hlt
    obtain ⟨r,hr,hr'⟩ := EReal.exists_between_coe_real hlt
    exact hr.not_ge ((caps r).mpr hr'.le)

end BanditRL.OnlineConvex

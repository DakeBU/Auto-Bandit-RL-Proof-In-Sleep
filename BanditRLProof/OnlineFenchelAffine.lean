import BanditRLProof.OnlineFenchelShape

/-!
Orabona, arXiv 1912.13213v10, Lemmas 6.22–6.23, p. 72. Positive scaling and finite shifts preserve the supremum
calculation at infinite values. Order reverses under conjugation.
-/

noncomputable section

namespace BanditRL.OnlineConvex

theorem scaled_cap (x : EReal) {a : ℝ} (ha : 0 < a) (b r : ℝ) :
    (a : EReal) * x - b ≤ (r : EReal) ↔ x ≤ (((r + b) / a : ℝ) : EReal) := by
  cases x with
  | top => rw [EReal.coe_mul_top_of_pos ha,EReal.top_sub_coe]; simp
  | bot => rw [EReal.coe_mul_bot_of_pos ha,EReal.bot_sub]; simp
  | coe x =>
    rw [← EReal.coe_mul,← EReal.coe_sub,EReal.coe_le_coe_iff,EReal.coe_le_coe_iff,
        le_div_iff₀ ha,mul_comm x a,sub_le_iff_le_add]

theorem affine_conjugate :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : E → EReal)
    (a b : ℝ), 0 < a → ∀ g u : E,
    fenchelConjugate (fun x => (a : EReal) * f x + b + (inner ℝ g x : EReal)) u =
      (a : EReal) * fenchelConjugate f (a⁻¹ • (u - g)) - b := by
  intro E inst ip f a b ha g u
  let h := fun x => (a : EReal) * f x + b + (inner ℝ g x : EReal)
  let v := a⁻¹ • (u - g)
  have caps (r : ℝ) :
      fenchelConjugate h u ≤ (r : EReal) ↔
      (a : EReal) * fenchelConjugate f v - b ≤ (r : EReal) := by
    rw [scaled_cap _ ha,fenchel_cap,fenchel_cap]
    apply forall_congr'
    intro x
    dsimp only [h,v]
    rw [real_inner_smul_left,inner_sub_left]
    cases f x with
    | top => rw [EReal.coe_mul_top_of_pos ha,EReal.top_add_coe,EReal.top_add_coe]; simp
    | bot =>
      rw [EReal.coe_mul_bot_of_pos ha,EReal.bot_add,EReal.bot_add]
      simp only [le_bot_iff,EReal.coe_ne_bot]
    | coe y =>
      rw [← EReal.coe_mul,← EReal.coe_add,← EReal.coe_add,
        EReal.coe_le_coe_iff,EReal.coe_le_coe_iff,← div_eq_inv_mul,← sub_div,div_le_iff₀ ha]
      constructor <;> intro hy <;> linarith
  apply le_antisymm
  · by_contra! hlt
    obtain ⟨r,hr,hr'⟩ := EReal.exists_between_coe_real hlt
    exact hr'.not_ge ((caps r).mpr hr.le)
  · by_contra! hlt
    obtain ⟨r,hr,hr'⟩ := EReal.exists_between_coe_real hlt
    exact hr'.not_ge ((caps r).mp hr.le)

theorem conjugate_antitone :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f h : E → EReal),
    (∀ x, f x ≤ h x) → ∀ u : E, fenchelConjugate h u ≤ fenchelConjugate f u := by
  intro E inst ip f h hle u
  exact iSup_mono (fun x => EReal.sub_le_sub le_rfl (hle x))

end BanditRL.OnlineConvex

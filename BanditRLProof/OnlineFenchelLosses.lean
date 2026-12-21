import BanditRLProof.OnlineFenchelShape

/-!
Orabona, arXiv 1912.13213v10, Examples 6.17–6.18, pp. 70–71. The hinge direction is nonzero. Both endpoints
have a margin-one maximizer and no uniqueness is assumed.
-/

noncomputable section

namespace BanditRL.OnlineConvex

theorem bounded_slope {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (k r : ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → inner ℝ u (t • v) ≤ t * k + r) : inner ℝ u v ≤ k := by
  by_contra! hk
  let t := (|r| + 1) / (inner ℝ u v - k)
  have hd := sub_pos.mpr hk
  have ht : 0 ≤ t := div_nonneg (by positivity) hd.le
  have he : t * (inner ℝ u v - k) = |r| + 1 := div_mul_cancel₀ _ hd.ne'
  have hx := h t ht
  rw [real_inner_smul_right] at hx
  linarith [le_abs_self r]

theorem linear_conjugate :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (z : E) (u : E),
    let f : E → EReal := fun x => inner ℝ z x
    (u = z → fenchelConjugate f u = 0) ∧ (u ≠ z → fenchelConjugate f u = ⊤) := by
  intro E inst ip z u f
  constructor
  · rintro rfl
    simp [fenchelConjugate, f]
  · intro hne
    by_contra ht
    obtain ⟨r,hr,_⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr ht)
    have h := (fenchel_cap _ _ _).mp hr.le
    have slope (v : E) : inner ℝ u v ≤ inner ℝ z v := by
      apply bounded_slope u v _ r
      intro t _
      have hx := EReal.coe_le_coe_iff.mp (h (t • v))
      rw [real_inner_smul_right z] at hx
      linarith
    have hpos := real_inner_self_pos.mpr (sub_ne_zero.mpr hne)
    rw [inner_sub_left] at hpos
    linarith [slope (u-z)]

theorem hinge_conjugate :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (z : E), z ≠ 0 →
    ∀ u : E,
    let f : E → EReal := fun x => (max (1 - inner ℝ z x) 0 : ℝ)
    (∀ a : ℝ, u = a • z → -1 ≤ a → a ≤ 0 →
      fenchelConjugate f u = (a : EReal) ∧
      ∃ x : E, inner ℝ z x = 1 ∧ (inner ℝ u x : EReal) - f x = fenchelConjugate f u) ∧
    ((¬ ∃ a : ℝ, u = a • z ∧ -1 ≤ a ∧ a ≤ 0) → fenchelConjugate f u = ⊤) := by
  intro E inst ip z hz u f
  have hd := real_inner_self_pos.mpr hz
  let d := inner ℝ z z
  constructor
  · intro a hu ha hb
    have bound : fenchelConjugate f u ≤ (a : EReal) := by
      apply (fenchel_cap f u a).mpr
      intro x
      apply EReal.coe_le_coe_iff.mpr
      rw [hu,real_inner_smul_left]
      rcases le_total (inner ℝ z x) 1 with h|h
      · apply le_max_of_le_left
        nlinarith
      · apply le_max_of_le_right
        nlinarith
    let x := d⁻¹ • z
    have hx : inner ℝ z x = 1 := by
      rw [show x = d⁻¹ • z from rfl,real_inner_smul_right]
      exact inv_mul_cancel₀ hd.ne'
    have hval : (inner ℝ u x : EReal) - f x = (a : EReal) := by
      simp [hu,real_inner_smul_left,f,hx]
    have he := le_antisymm bound
      (hval.symm.le.trans (le_iSup (fun y => (inner ℝ u y : EReal) - f y) x))
    exact ⟨he,x,hx,hval.trans he.symm⟩
  · intro hout
    by_contra ht
    obtain ⟨r,hr,_⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr ht)
    have h := (fenchel_cap _ _ _).mp hr.le
    have slope (v : E) : inner ℝ u v ≤ max (-inner ℝ z v) 0 := by
      apply bounded_slope u v _ (r + 1)
      intro t ht
      have hx : inner ℝ u (t • v) - r ≤ max (1 - inner ℝ z (t • v)) 0 :=
        EReal.coe_le_coe_iff.mp (h (t • v))
      rw [real_inner_smul_right z] at hx
      have hl := mul_le_mul_of_nonneg_left (le_max_left (-inner ℝ z v) 0) ht
      have hr' := mul_le_mul_of_nonneg_left (le_max_right (-inner ℝ z v) 0) ht
      rcases max_choice (1 - t * inner ℝ z v) 0 with he|he <;> rw [he] at hx <;> linarith
    let a := inner ℝ u z / d
    have had : a * d = inner ℝ u z := div_mul_cancel₀ _ hd.ne'
    have hu : inner ℝ u z ≤ 0 := by
      simpa only [max_eq_right (neg_nonpos.mpr hd.le)] using slope z
    have hl : -inner ℝ u z ≤ d := by
      have hv := slope (-z)
      rw [inner_neg_right,inner_neg_right,neg_neg,max_eq_left hd.le] at hv
      exact hv
    have ha : -1 ≤ a := by
      apply (le_div_iff₀ hd).mpr
      change -1 * d ≤ inner ℝ u z
      linarith
    have hb : a ≤ 0 := div_nonpos_of_nonpos_of_nonneg hu hd.le
    let v := u - a • z
    have hv : inner ℝ z v = 0 := by
      dsimp only [v]
      rw [inner_sub_right,real_inner_smul_right,real_inner_comm u z]
      exact sub_eq_zero.mpr had.symm
    have hle := slope v
    rw [hv,neg_zero,max_self] at hle
    have he : v = 0 := by
      by_contra hn
      have hpos := real_inner_self_pos.mpr hn
      have hdiff : inner ℝ v v = inner ℝ u v - a * inner ℝ z v :=
        (inner_sub_left _ _ _).trans (by rw [real_inner_smul_left])
      rw [hdiff,hv,mul_zero,sub_zero] at hpos
      exact hle.not_gt hpos
    exact hout ⟨a,sub_eq_zero.mp he,ha,hb⟩

end BanditRL.OnlineConvex

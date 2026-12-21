import BanditRLProof.OnlineDualSize
import BanditRLProof.OnlineFenchelLosses

/-!
Orabona, arXiv 1912.13213v10, Examples 6.19 and 6.21, pp. 71–72. A general norm and its dual in a shared pairing.
Both formulas include the zero space.
-/

open BanditRL.OnlineLearning.GroupNorm

noncomputable section

namespace BanditRL.OnlineConvex

theorem squared_norm_conjugate :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p : E → ℝ}, normLaw p → ∀ u : E,
    fenchelConjugate (fun x => ((p x ^ 2 / 2 : ℝ) : EReal)) u =
      ((dualSize p u ^ 2 / 2 : ℝ) : EReal) := by
  intro E inst ip fd p hp u
  let D := dualSize p u
  have hn : 0 ≤ D := (dual_bounds hp u).2.1
  have ok : D = 0 ∨ Nontrivial E := by
    by_cases hu : u = 0
    · exact .inl (((dual_norm_law hp).2.1 u).mpr hu)
    · exact .inr ⟨⟨u,0,hu⟩⟩
  obtain ⟨v,hv,he⟩ := (prescribed_radius hp u D hn).mpr ok
  apply le_antisymm
  · apply (fenchel_cap _ _ _).mpr
    intro x
    have h := (le_abs_self _).trans ((dual_bounds hp u).2.2 x)
    apply EReal.coe_le_coe_iff.mpr
    nlinarith [sq_nonneg (p x - dualSize p u)]
  · refine le_trans ?_ (le_iSup (fun x => (inner ℝ u x : EReal) -
      ((p x ^ 2 / 2 : ℝ) : EReal)) v)
    rw [← EReal.coe_sub,EReal.coe_le_coe_iff,he,hv]
    dsimp only [D]
    linarith

theorem norm_conjugate :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p : E → ℝ}, normLaw p → ∀ u : E,
    fenchelConjugate (fun x => (p x : EReal)) u = if dualSize p u ≤ 1 then 0 else ⊤ := by
  intro E inst ip fd p hp u
  split_ifs with hu
  · apply le_antisymm
    · rw [← EReal.coe_zero,fenchel_cap]
      intro x
      rw [sub_zero,EReal.coe_le_coe_iff]
      exact ((le_abs_self _).trans ((dual_bounds hp u).2.2 x)).trans
        (mul_le_of_le_one_left (hp.1 x) hu)
    · refine le_trans ?_ (le_iSup (fun x => (inner ℝ u x : EReal) - (p x:EReal)) 0)
      rw [inner_zero_right,(hp.2.1 0).mpr rfl,EReal.coe_zero,sub_zero]
  · by_contra ht
    obtain ⟨r,hr,_⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr ht)
    obtain ⟨v,hv,he⟩ := (dual_bounds hp u).1
    apply hu
    rw [← he]
    apply le_trans _ hv
    apply bounded_slope u v (p v) r
    intro t ht
    have h : inner ℝ u (t • v) - r ≤ p (t • v) :=
      EReal.coe_le_coe_iff.mp ((fenchel_cap _ _ _).mp hr.le (t • v))
    rw [hp.2.2.1,abs_of_nonneg ht] at h
    linarith

end BanditRL.OnlineConvex

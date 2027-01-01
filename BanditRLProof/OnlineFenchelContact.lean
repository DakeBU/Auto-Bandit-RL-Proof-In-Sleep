import BanditRLProof.OnlineFenchelShape
import BanditRLProof.OnlineSubgradientBasic

/-!
Orabona, arXiv 1912.13213v10, Fenchel–Young inequality and Theorem 6.14, pp. 69–70. Properness suffices for
the contact equivalences. Reciprocity uses closed convex biconjugation in finite dimension.
-/

noncomputable section

namespace BanditRL.OnlineConvex

theorem fenchel_contact :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : E → EReal),
    SourceProper f → ∀ x u : E,
    let h := fun y => (inner ℝ u y : EReal) - f y
    (inner ℝ u x : EReal) ≤ f x + fenchelConjugate f u ∧
    (u ∈ SourceSubdifferential f x ↔ ∀ y, h y ≤ h x) ∧
    ((∀ y, h y ≤ h x) ↔ f x + fenchelConjugate f u = (inner ℝ u x : EReal)) := by
  intro E inst ip f hf x u h
  have hmax : (∀ y, h y ≤ h x) ↔ fenchelConjugate f u ≤ h x :=
    (iSup_le_iff (f := h)).symm
  have hstar : h x ≤ fenchelConjugate f u := le_iSup h x
  have hy : (inner ℝ u x : EReal) ≤ f x + fenchelConjugate f u := by
    rw [add_comm]
    exact (EReal.sub_le_iff_le_add (.inl (hf.1 x)) (.inr (fenchel_ne_bot f hf u))).mp hstar
  have eq : (∀ y, h y ≤ h x) ↔ f x + fenchelConjugate f u = (inner ℝ u x : EReal) := by
    rw [hmax]
    unfold h
    rw [EReal.le_sub_iff_add_le (.inl (hf.1 x)) (.inr (EReal.coe_ne_top _)),add_comm]
    exact ⟨fun hl => le_antisymm hl hy,fun he => he.le⟩
  refine ⟨hy,?_,eq⟩
  by_cases ht : f x = ⊤
  · constructor
    · intro hg
      have hx : f x < ⊤ := subgradient_point_finite f hf x u hg
      exact (hx.ne ht).elim
    · intro hg
      have hi := eq.mp hg
      rw [ht, EReal.top_add_of_ne_bot (fenchel_ne_bot f hf u)] at hi
      exact ((EReal.coe_ne_top _) hi.symm).elim
  · let a := (f x).toReal
    have hx : f x = (a : EReal) := (EReal.coe_toReal ht (hf.1 x)).symm
    have hh : h x = ((inner ℝ u x - a : ℝ) : EReal) := by
      unfold h
      rw [hx,EReal.coe_sub]
    rw [hmax,hh,fenchel_cap]
    change (∀ y, f x + (inner ℝ u (y-x) : EReal) ≤ f y) ↔ _
    apply forall_congr'
    intro y
    rw [hx,← EReal.coe_add,inner_sub_right]
    rw [show a + (inner ℝ u y - inner ℝ u x) = inner ℝ u y - (inner ℝ u x - a) by ring]

theorem fenchel_exchange :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → EReal), SourceProper f → SourceClosed f → IsConvexExtended f →
    ∀ x u : E, (u ∈ SourceSubdifferential f x ↔ x ∈ SourceSubdifferential (fenchelConjugate f) u) := by
  intro E inst ip fd f hf hc hv x u
  have hp := (fenchel_proper f hv).mpr hf
  have left := (fenchel_contact f hf x u).2.1.trans (fenchel_contact f hf x u).2.2
  have right := (fenchel_contact _ hp u x).2.1.trans (fenchel_contact _ hp u x).2.2
  rw [fenchel_biconjugate f hf hc hv x, add_comm, real_inner_comm] at right
  exact left.trans right.symm

end BanditRL.OnlineConvex

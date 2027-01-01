import BanditRLProof.OnlineFenchel

/-!
Orabona, arXiv 1912.13213v10, Theorem 6.13, pp. 68–69. Closedness and convexity use no input regularity.
The equivalence of properness uses a finite-dimensional affine minorant.
-/

noncomputable section

namespace BanditRL.OnlineConvex

theorem fenchel_cap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (u : E) (r : ℝ) :
    fenchelConjugate f u ≤ (r : EReal) ↔
      ∀ x, ((inner ℝ u x - r : ℝ) : EReal) ≤ f x := by
  unfold fenchelConjugate
  rw [iSup_le_iff]
  apply forall_congr'
  intro x
  rw [EReal.coe_sub,
    EReal.sub_le_iff_le_add (.inr (EReal.coe_ne_top r)) (.inr (EReal.coe_ne_bot r)),
    EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot r)) (.inl (EReal.coe_ne_top r)),
    add_comm]

theorem fenchel_shape :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : E → EReal),
    SourceClosed (fenchelConjugate f) ∧ IsConvexExtended (fenchelConjugate f) := by
  intro E inst ip f
  constructor
  · intro r
    simp only [fenchel_cap, Set.setOf_forall]
    refine isClosed_iInter (fun x => isClosed_le ?_ continuous_const)
    exact continuous_coe_real_ereal.comp ((continuous_id.inner continuous_const).sub continuous_const)
  · intro v hv w hw a b ha hb hab
    change fenchelConjugate f v.1 ≤ (v.2 : EReal) at hv
    change fenchelConjugate f w.1 ≤ (w.2 : EReal) at hw
    change fenchelConjugate f (a • v.1 + b • w.1) ≤ ((a*v.2 + b*w.2 : ℝ) : EReal)
    apply (fenchel_cap _ _ _).mpr
    intro x
    have hv' := (fenchel_cap _ _ _).mp hv x
    have hw' := (fenchel_cap _ _ _).mp hw x
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    cases h : f x with
    | top => exact le_top
    | bot =>
      rw [h] at hv'
      exact False.elim ((EReal.coe_ne_bot _) (eq_bot_iff.mpr hv'))
    | coe r =>
      rw [h, EReal.coe_le_coe_iff] at hv' hw'
      rw [EReal.coe_le_coe_iff]
      calc
        _ = a * (inner ℝ v.1 x - v.2) + b * (inner ℝ w.1 x - w.2) := by ring
        _ ≤ a*r + b*r := add_le_add (mul_le_mul_of_nonneg_left hv' ha)
          (mul_le_mul_of_nonneg_left hw' hb)
        _ = r := by rw [← add_mul,hab,one_mul]

theorem fenchel_ne_bot {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (hf : SourceProper f) (u : E) : fenchelConjugate f u ≠ ⊥ := by
  obtain ⟨x,r,hx⟩ := hf.2
  have h : (inner ℝ u x : EReal) - f x ≤ fenchelConjugate f u :=
    le_iSup (fun y => (inner ℝ u y : EReal) - f y) x
  rw [hx, ← EReal.coe_sub] at h
  exact (lt_of_lt_of_le (EReal.bot_lt_coe _) h).ne'

theorem fenchel_of_bottom {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (x : E) (hx : f x = ⊥) :
    fenchelConjugate f = (fun _ => ⊤) := by
  funext u
  have h : (inner ℝ u x : EReal) - f x ≤ fenchelConjugate f u :=
    le_iSup (fun y => (inner ℝ u y : EReal) - f y) x
  rw [hx,EReal.sub_bot (EReal.coe_ne_bot _)] at h
  exact eq_top_iff.mpr h

theorem fenchel_of_top {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    fenchelConjugate (fun _ : E => ⊤) = (fun _ => ⊥) := by
  funext u
  simp [fenchelConjugate,EReal.sub_top]

theorem fenchel_proper :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → EReal), IsConvexExtended f →
      (SourceProper (fenchelConjugate f) ↔ SourceProper f) := by
  intro E inst ip fd f hv
  constructor
  · intro h
    have noBot (x : E) : f x ≠ ⊥ := by
      intro hx
      obtain ⟨u,r,hu⟩ := h.2
      rw [fenchel_of_bottom f x hx] at hu
      exact (EReal.coe_ne_top _) hu.symm
    refine ⟨noBot,?_⟩
    by_contra hempty
    have ht : f = (fun _ => ⊤) := by
      funext x
      by_contra hx
      exact hempty ⟨x,(f x).toReal,(EReal.coe_toReal hx (noBot x)).symm⟩
    have hb := h.1 0
    rw [ht,fenchel_of_top] at hb
    exact hb rfl
  · intro hf
    refine ⟨fenchel_ne_bot f hf,?_⟩
    obtain ⟨x,r,hx⟩ := hf.2
    have hdom : (effectiveDomain f).Nonempty :=
      ⟨x, show f x < ⊤ by rw [hx]; exact EReal.coe_lt_top _⟩
    obtain ⟨a,b,hab⟩ := convex_affine_minorant f hf.1 hv hdom
    let u := (InnerProductSpace.toDual ℝ E).symm a
    have hu (y : E) : inner ℝ u y = a y := InnerProductSpace.toDual_symm_apply
    have hcap : fenchelConjugate f u ≤ ((-b : ℝ) : EReal) := by
      apply (fenchel_cap f u (-b)).mpr
      intro y
      rw [hu,sub_neg_eq_add]
      exact hab y
    exact ⟨u,(fenchelConjugate f u).toReal,
      (EReal.coe_toReal (hcap.trans_lt (EReal.coe_lt_top _)).ne (fenchel_ne_bot f hf u)).symm⟩

end BanditRL.OnlineConvex

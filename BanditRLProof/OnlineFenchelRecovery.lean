import BanditRLProof.OnlineFenchelShape

/-!
Orabona, arXiv 1912.13213v10, Theorem 6.13, p. 69, last clause. Recovery under the extended-real conventions of
Definition 2.3, with a counterexample to the unqualified statement in this edition.
-/

noncomputable section

namespace BanditRL.OnlineConvex

/-- An improper closed convex function with both infinite values, using Definition 2.3. -/
def well (x : ℝ) : EReal := if x = 0 then ⊥ else ⊤

theorem exact_recovery :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → EReal), SourceClosed f → IsConvexExtended f →
    (fenchelConjugate (fenchelConjugate f) = f ↔
      SourceProper f ∨ f = (fun _ => ⊤) ∨ f = (fun _ => ⊥)) := by
  classical
  intro E inst ip fd f hc hv
  constructor
  · intro h
    by_cases hb : ∃ x, f x = ⊥
    · obtain ⟨x,hx⟩ := hb
      right; right
      exact h.symm.trans (by rw [fenchel_of_bottom f x hx,fenchel_of_top])
    push Not at hb
    by_cases ht : ∀ x, f x = ⊤
    · exact Or.inr (Or.inl (funext ht))
    push Not at ht
    obtain ⟨x,hx⟩ := ht
    exact Or.inl ⟨hb,x,(f x).toReal,(EReal.coe_toReal hx (hb x)).symm⟩
  · rintro (hp|ht|hb)
    · exact funext (fenchel_biconjugate f hp hc hv)
    · rw [ht,fenchel_of_top,fenchel_of_bottom _ (0 : E) rfl]
    · rw [hb,fenchel_of_bottom (fun _ : E => ⊥) 0 rfl,fenchel_of_top]

theorem failed_recovery :
  SourceClosed well ∧ IsConvexExtended well ∧ ¬ SourceProper well ∧
  fenchelConjugate well = (fun _ => ⊤) ∧
  fenchelConjugate (fenchelConjugate well) 1 = ⊥ ∧ well 1 = ⊤ := by
  have h0 : well 0 = ⊥ := by simp [well]
  have h1 : well 1 = ⊤ := by simp [well]
  have htop := fenchel_of_bottom well 0 h0
  have test (x r : ℝ) : well x ≤ (r : EReal) ↔ x = 0 := by
    by_cases hx : x = 0
    · simp [well,hx]
    · simp [well,hx,EReal.coe_ne_top]
  refine ⟨?_,?_,fun hp => hp.1 0 h0,htop,?_,h1⟩
  · intro r
    rw [show {x | well x ≤ (r:EReal)} = {0} from Set.ext (fun x => test x r)]
    exact isClosed_singleton
  · intro v hv w hw a b _ _ _
    have hx := (test v.1 v.2).mp hv
    have hy := (test w.1 w.2).mp hw
    apply (test _ _).mpr
    change a * v.1 + b * w.1 = 0
    rw [hx,hy,mul_zero,mul_zero,add_zero]
  · rw [htop,fenchel_of_top]

end BanditRL.OnlineConvex

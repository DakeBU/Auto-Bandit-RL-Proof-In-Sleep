import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
Agarwal et al., June 27, 2026. Definitions 8.1 and 8.2, pp. 96–97. Give an equivalent
supremum test for pointwise Euclidean norm bounds and a sample identity.
-/

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- An upper bound on a finite real supremum of norms, with boundedness explicit. -/
def normBudget {F : Type*} {d : ℕ} (X : F → EuclideanSpace ℝ (Fin d)) (B : ℝ) : Prop :=
  BddAbove (Set.range (fun f => ‖X f‖)) ∧ (⨆ f, ‖X f‖) ≤ B

/-- Stage error identity with two pointwise norm bounds of at least one. -/
def factors {F : Type*} {d : ℕ} (E : F → F → ℝ)
    (X W : F → EuclideanSpace ℝ (Fin d)) (B C : ℝ) : Prop :=
  1 ≤ B ∧ 1 ≤ C ∧ (∀ f, ‖X f‖ ≤ B) ∧ (∀ g, ‖W g‖ ≤ C) ∧
    ∀ f g, E f g = ⟪X f,W g⟫

/-- Existence at each preterminal date of factors in the same dimension. -/
def rankBound {F : Type*} (H d : ℕ) (E : ℕ → F → F → ℝ) : Prop :=
  ∀ h < H, ∃ (X W : F → EuclideanSpace ℝ (Fin d)) (B C : ℝ), factors (E h) X W B C

theorem sup_norm_budget {F : Type*} [Nonempty F] {d : ℕ}
    (X : F → EuclideanSpace ℝ (Fin d)) (B : ℝ) :
    (∀ f, ‖X f‖ ≤ B) ↔ normBudget X B := by
  constructor
  · intro h
    exact ⟨⟨B,by rintro _ ⟨f,rfl⟩; exact h f⟩,ciSup_le h⟩
  · rintro ⟨hb,hs⟩ f
    exact (le_ciSup hb f).trans hs

theorem factor_budgets :
  ∀ {F : Type*} [Nonempty F] {d : ℕ} (E : F → F → ℝ)
    (X W : F → EuclideanSpace ℝ (Fin d)) (B C : ℝ),
    factors E X W B C ↔ 1 ≤ B ∧ 1 ≤ C ∧ normBudget X B ∧ normBudget W C ∧
      ∀ f g, E f g = ⟪X f,W g⟫ := by
  intro F _ d E X W B C
  rw [← sup_norm_budget,← sup_norm_budget]
  rfl

theorem error_size {F : Type*} {d : ℕ} {E : F → F → ℝ}
    {X W : F → EuclideanSpace ℝ (Fin d)} {B C : ℝ}
    (hf : factors E X W B C) (f g : F) : |E f g| ≤ B*C := by
  obtain ⟨hb,_,hx,hw,he⟩ := hf
  rw [he]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (hx f) (hw g) (norm_nonneg _) (zero_le_one.trans hb))

theorem sample_factors {F Z : Type*} [Nonempty F] [MeasurableSpace Z]
    (H d : ℕ) (E : ℕ → F → F → ℝ) (ν : ℕ → F → F → Measure Z)
    (L : ℕ → F → Z → ℝ)
    (he : ∀ h < H, ∀ f g, Integrable (L h g) (ν h f g) →
      (∫ z, L h g z ∂ν h f g) = E h f g) :
    ((∀ h < H, ∀ f g, Integrable (L h g) (ν h f g)) ∧ rankBound H d E) ↔
    ∀ h < H, ∃ (X W : F → EuclideanSpace ℝ (Fin d)) (B C : ℝ),
      1 ≤ B ∧ 1 ≤ C ∧ normBudget X B ∧ normBudget W C ∧
      ∀ f g, Integrable (L h g) (ν h f g) ∧
        (∫ z, L h g z ∂ν h f g) = ⟪X f,W g⟫ := by
  constructor
  · rintro ⟨hi,hr⟩ h hh
    obtain ⟨X,W,B,C,hf⟩ := hr h hh
    obtain ⟨hb,hc,hx,hw,eq⟩ := (factor_budgets _ _ _ _ _).mp hf
    exact ⟨X,W,B,C,hb,hc,hx,hw,fun f g =>
      ⟨hi h hh f g,(he h hh f g (hi h hh f g)).trans (eq f g)⟩⟩
  · intro ha
    constructor
    · intro h hh f g
      obtain ⟨_,_,_,_,_,_,_,_,hs⟩ := ha h hh
      exact (hs f g).1
    · intro h hh
      obtain ⟨X,W,B,C,hb,hc,hx,hw,hs⟩ := ha h hh
      exact ⟨X,W,B,C,(factor_budgets _ _ _ _ _).mpr ⟨hb,hc,hx,hw,
        fun f g => (he h hh f g (hs f g).1).symm.trans (hs f g).2⟩⟩

end BanditRLProof.RL.BellmanRank

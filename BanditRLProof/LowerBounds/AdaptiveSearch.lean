import BanditRLProof.LowerBounds.GaussianTest
/-!
Agarwal et al., June 27, 2026, Appendix B, pp. 205–206. A reference comparison without conditioning on a future miss event.
The seed law is shared across keys. Each response has a visible component and a noisy scalar.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace BanditRLProof.LowerBounds

/-- A measurable algorithm with internal state. With n+1 calls remaining the current index is n. -/
structure SearchRule (A Q Y X : Type*) [MeasurableSpace A] [MeasurableSpace Q]
    [MeasurableSpace Y] [MeasurableSpace X] where
  ask : ℕ → X → Q
  move : ℕ → X → Y → ℝ → X
  guess : X → A
  ask_meas : ∀ n, Measurable (ask n)
  move_meas : ∀ n, Measurable (fun z : X × Y × ℝ => move n z.1 z.2.1 z.2.2)
  guess_meas : Measurable guess

/-- Probability of returning the hidden action with the stated number of calls remaining. -/
def recovery {A Q Y X : Type*} [MeasurableSpace A] [MeasurableSpace Q]
    [MeasurableSpace Y] [MeasurableSpace X] [DecidableEq A] (D : SearchRule A Q Y X)
    (S : A → Q → Y) (r : A → Q → ℝ) (k : A) : ℕ → X → ℝ
  | 0, x => if D.guess x = k then 1 else 0
  | n+1, x =>
    let q := D.ask n x
    ∫ z, recovery D S r k n (D.move n x (S k q) (r k q + z)) ∂gaussianReal 0 1

theorem unit_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) (hb : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) : Integrable f μ :=
  (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]
    exact (hb x).2)

theorem recovery_regular :
  ∀ {A Q Y X : Type*} [MeasurableSpace A] [MeasurableSpace Q]
    [MeasurableSpace Y] [MeasurableSpace X] [DecidableEq A] [MeasurableSingletonClass A]
    [Finite Q] [MeasurableSingletonClass Q]
    (D : SearchRule A Q Y X) (S : A → Q → Y) (r : A → Q → ℝ) (k : A) (n : ℕ),
    Measurable (recovery D S r k n) ∧ ∀ x, recovery D S r k n x ∈ Set.Icc (0:ℝ) 1 := by
  intro A Q Y X _ _ _ _ _ _ _ _ D S r k n
  induction n with
  | zero =>
    constructor
    · simp only [recovery]
      exact Measurable.ite (D.guess_meas (measurableSet_singleton k))
        measurable_const measurable_const
    · intro x
      rw [recovery]
      split <;> simp
  | succ n ih =>
    let f : X → ℝ → ℝ := fun x z =>
      recovery D S r k n (D.move n x (S k (D.ask n x)) (r k (D.ask n x) + z))
    have hm : Measurable (Function.uncurry f) := by
      have hq : Measurable (fun w : X × ℝ => D.ask n w.1) :=
        (D.ask_meas n).comp measurable_fst
      have hs := (measurable_of_finite (S k)).comp hq
      have hr := ((measurable_of_finite (r k)).comp hq).add measurable_snd
      exact ih.1.comp ((D.move_meas n).comp (measurable_fst.prodMk (hs.prodMk hr)))
    simp only [recovery]
    refine ⟨(StronglyMeasurable.integral_prod_right (f := f) hm.stronglyMeasurable).measurable,?_⟩
    intro x
    have hx : Measurable (f x) := hm.comp (measurable_const.prodMk measurable_id)
    have hi : Integrable (f x) (gaussianReal 0 1) := unit_integrable hx (fun _ => ih.2 _)
    refine ⟨integral_nonneg (fun _ => (ih.2 _).1),?_⟩
    have h := integral_mono hi (integrable_const (1:ℝ)) (fun z => (ih.2 _).2)
    simpa only [integral_const,probReal_univ,one_smul] using h

theorem shift_integral (r : ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ z, f (r + z) ∂gaussianReal 0 1) = ∫ y, f y ∂gaussianReal r 1 := by
  have hm : Measurable (r + ·) := measurable_const.add measurable_id
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable,
      gaussianReal_map_const_add,zero_add]

theorem integrated_total {A X : Type*} [Fintype A] [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (f : A → X → ℝ)
    (hf : ∀ k, Measurable (f k)) (hb : ∀ k x, f k x ∈ Set.Icc (0:ℝ) 1)
    (B : ℝ) (h : ∀ x, (∑ k, f k x) ≤ B) :
    (∑ k, ∫ x, f k x ∂ν) ≤ B := by
  have hi : ∀ k ∈ Finset.univ, Integrable (f k) ν := fun k _ => unit_integrable (hf k) (hb k)
  rw [← integral_finset_sum _ hi]
  have hu := integral_mono (integrable_finset_sum _ hi) (integrable_const B) h
  simpa using hu

theorem search_step {A Q Y X : Type*} [MeasurableSpace A] [MeasurableSpace Q]
    [MeasurableSpace Y] [MeasurableSpace X] [DecidableEq A] [MeasurableSingletonClass A]
    [Finite Q] [MeasurableSingletonClass Q]
    (D : SearchRule A Q Y X) (S : A → Q → Y) (r : A → Q → ℝ)
    (k : A) (n : ℕ) (x : X) (y : Y) (t δ : ℝ)
    (hs : S k (D.ask n x) = y) (hr : |r k (D.ask n x) - t| ≤ δ) :
    recovery D S r k (n+1) x ≤
      (∫ z, recovery D S r k n (D.move n x y (t+z)) ∂gaussianReal 0 1) + δ/2 := by
  let f := fun w => recovery D S r k n (D.move n x y w)
  have ha := recovery_regular D S r k n
  have hf : Measurable f := ha.1.comp ((D.move_meas n).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  have hb := unit_test (r k (D.ask n x)) t f hf (fun _ => ha.2 _)
  simp only [recovery,hs]
  change (∫ z, f (r k (D.ask n x)+z) ∂gaussianReal 0 1) ≤
    (∫ z, f (t+z) ∂gaussianReal 0 1) + δ/2
  rw [shift_integral _ _ hf,shift_integral _ _ hf]
  linarith only [(abs_le.mp hb).2,hr]

theorem adaptive_sum :
  ∀ {A Q Y X : Type*} [MeasurableSpace A] [MeasurableSpace Q]
    [MeasurableSpace Y] [MeasurableSpace X] [DecidableEq A] [MeasurableSingletonClass A]
    [Finite Q] [MeasurableSingletonClass Q] [Fintype A]
    (D : SearchRule A Q Y X) (S : A → Q → Y) (r : A → Q → ℝ)
    (s₀ : Q → Y) (r₀ : Q → ℝ) (E : Q → Finset A) (b : ℕ) (δ : ℝ),
    0 ≤ δ → (∀ q, (E q).card ≤ b) →
    (∀ q k, k ∉ E q → S k q = s₀ q ∧ |r k q - r₀ q| ≤ δ) →
    ∀ (n : ℕ) (x : X), (∑ k, recovery D S r k n x) ≤
      1 + n * ((b:ℝ) + Fintype.card A * (δ/2)) := by
  intro A Q Y X _ _ _ _ _ _ _ _ _ D S r s₀ r₀ E b δ hd hE hcmp n
  induction n with
  | zero =>
    intro x
    simp [recovery]
  | succ n ih =>
    intro x
    let q := D.ask n x
    let next := fun z : ℝ => D.move n x (s₀ q) (r₀ q + z)
    have hn : Measurable next := (D.move_meas n).comp
      (measurable_const.prodMk (measurable_const.prodMk (measurable_const.add measurable_id)))
    let f : A → ℝ → ℝ := fun k z => recovery D S r k n (next z)
    have hf : ∀ k, Measurable (f k) := fun k => (recovery_regular D S r k n).1.comp hn
    have hb : ∀ k z, f k z ∈ Set.Icc (0:ℝ) 1 := fun k z => (recovery_regular D S r k n).2 _
    have ht := integrated_total (gaussianReal 0 1) f hf hb _ (fun z => ih (next z))
    have hx : ∀ k, recovery D S r k (n+1) x ≤
        (∫ z, f k z ∂gaussianReal 0 1) + δ/2 + (if k ∈ E q then 1 else 0) := by
      intro k
      by_cases he : k ∈ E q
      · rw [if_pos he]
        refine ((recovery_regular D S r k (n+1)).2 x).2.trans ?_
        have hp : 0 ≤ ∫ z, f k z ∂gaussianReal 0 1 := integral_nonneg fun z => (hb k z).1
        linarith only [hp,hd]
      · rw [if_neg he,add_zero]
        exact search_step D S r k n x (s₀ q) (r₀ q) δ (hcmp q k he).1 (hcmp q k he).2
    have h := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hx k)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_boole,
      Finset.card_univ,nsmul_eq_mul] at h
    have heq : Finset.univ.filter (fun k => k ∈ E q) = E q := by ext; simp
    rw [heq] at h
    have hh : ((E q).card : ℝ) ≤ b := by exact_mod_cast hE q
    push_cast
    linarith only [ht,h,hh]

theorem seeded_sum :
  ∀ {A Q Y X : Type*} [MeasurableSpace A] [MeasurableSpace Q]
    [MeasurableSpace Y] [MeasurableSpace X] [DecidableEq A] [MeasurableSingletonClass A]
    [Finite Q] [MeasurableSingletonClass Q] [Fintype A]
    (D : SearchRule A Q Y X) (S : A → Q → Y) (r : A → Q → ℝ)
    (s₀ : Q → Y) (r₀ : Q → ℝ) (E : Q → Finset A) (b : ℕ) (δ : ℝ),
    0 ≤ δ → (∀ q, (E q).card ≤ b) →
    (∀ q k, k ∉ E q → S k q = s₀ q ∧ |r k q - r₀ q| ≤ δ) →
    ∀ (n : ℕ) (ν : Measure X) [IsProbabilityMeasure ν],
      (∑ k, ∫ x, recovery D S r k n x ∂ν) ≤
        1 + n * ((b:ℝ) + Fintype.card A * (δ/2)) := by
  intro A Q Y X _ _ _ _ _ _ _ _ _ D S r s₀ r₀ E b δ hd hE hcmp n ν _
  exact integrated_total ν (fun k => recovery D S r k n)
    (fun k => (recovery_regular D S r k n).1)
    (fun k => (recovery_regular D S r k n).2) _
    (adaptive_sum D S r s₀ r₀ E b δ hd hE hcmp n)

end BanditRLProof.LowerBounds

import BanditRLProof.RL.HistoryComparison

/-!
Discounted optimality in the June 2026 draft, Theorems 1.7 and 1.8.
The second result has an explicit domain restriction. See BellmanShift for
the failure of the unrestricted converse on countably infinite states.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace BanditRLProof.DiscountedRL
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
  [Countable S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
  {P : Kernel (S × A) S} [IsMarkovKernel P] {r : S × A → ℝ} {γ : ℝ}
  {v : S → ℝ} {q : S × A → ℝ} {f : S → A}

private theorem sup_at {I : Type*} (g : I → ℝ) (i : I) (a : ℝ)
    (h : g i = a) (hu : ∀ j, g j ≤ a) : (⨆ j, g j) = a := by
  have hg : IsGreatest (Set.range g) a := ⟨⟨i,h⟩,by rintro _ ⟨j,rfl⟩; exact hu j⟩
  exact hg.csSup_eq

theorem Candidate.identify (c : Candidate P r γ v q f) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (hγ : 0 ≤ γ) (hlt : γ < 1) :
    topQ P r γ = q ∧ topV P r γ = v ∧ maxValue q = v := by
  refine ⟨?_,?_,?_⟩
  · funext x
    exact sup_at (fun π => historyQ P π r γ x) (fixedRule f) (q x)
      (c.history_best hr hγ hlt ⟨[],x⟩)
      (fun π => c.history_le π hr hγ hlt ⟨[],x⟩)
  · funext s
    exact sup_at (fun π => historyV P π r γ s) (fixedRule f) (v s)
      (c.state_best hr hγ hlt s) (fun π => c.state_le π hr hγ hlt s)
  · funext s
    exact sup_at (fun a => q (s,a)) (f s) (v s) (c.best s) (c.upper s)

/-- Theorem 1.7, printed p. 6. One deterministic stationary rule simultaneously
attains both suprema over all randomized history policies. -/
theorem simultaneous (P : Kernel (S × A) S) [IsMarkovKernel P]
    (r : S × A → ℝ) (γ : ℝ) :
  (∀ x, r x ∈ Set.Icc 0 1) → 0 ≤ γ → γ < 1 → Nonempty A →
  ∃ f : S → A,
    let π := Kernel.deterministic f (measurable_of_countable f)
    (∀ s, stateValue P π r γ s = historyV P (fixedRule f) r γ s ∧
      historyV P (fixedRule f) r γ s = ⨆ ρ : Policy S A, historyV P ρ r γ s) ∧
    (∀ x, actionValue P π r γ x = historyQ P (fixedRule f) r γ x ∧
      historyQ P (fixedRule f) r γ x = ⨆ ρ : Policy S A, historyQ P ρ r γ x) := by
  intro hr hγ hlt ha
  letI : Nonempty A := ha
  obtain ⟨v,q,f,c⟩ := candidate_exists P hr hγ hlt
  obtain ⟨hq,hv,_⟩ := c.identify hr hγ hlt
  refine ⟨f,?_,?_⟩
  · intro s
    have h := c.state_best hr hγ hlt s
    exact ⟨(deterministic_consistency P f hr hγ hlt s).trans
      ((c.stationary_action hr hγ hlt _).trans ((c.best s).trans h.symm)),
      h.trans (congrFun hv s).symm⟩
  · intro x
    have h : historyQ P (fixedRule f) r γ x = q x :=
      c.history_best hr hγ hlt ⟨[],x⟩
    exact ⟨(c.stationary_action hr hγ hlt x).trans h.symm,h.trans (congrFun hq x).symm⟩

omit [Countable S] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [IsMarkovKernel P] in
private theorem of_solves [Nonempty A] (hb : ∃ B : ℝ, ∀ x, |q x| ≤ B)
    (he : solves P r γ q) : ∃ g, Candidate P r γ (maxValue q) q g := by
  have ex (s : S) : ∃ a, ∀ b, q (s,b) ≤ q (s,a) := by
    obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ
      (fun a : A => q (s,a)) Finset.univ_nonempty
    exact ⟨a, fun b => ha b (Finset.mem_univ b)⟩
  choose g hg using ex
  have hm (s : S) : maxValue q s = q (s,g s) :=
    sup_at (fun a => q (s,a)) (g s) _ rfl (hg s)
  refine ⟨g,?_,hb,fun x => (he x).2.symm,fun s => (hm s).symm,
    fun s a => (hg s a).trans_eq (hm s).symm⟩
  obtain ⟨B,hB⟩ := hb
  exact ⟨B,fun s => by rw [hm]; exact hB _⟩

/-- Bounded interpretation of Theorem 1.8, pp. 7–9, including equation (1.5).
The uniform bound restricts the candidate domain on countably infinite spaces.
Every fixed choice among ties attains both suprema. -/
theorem bounded_criterion (P : Kernel (S × A) S) [IsMarkovKernel P]
    (r : S × A → ℝ) (γ : ℝ) :
  (∀ x, r x ∈ Set.Icc 0 1) → 0 ≤ γ → γ < 1 → Nonempty A →
  (∀ s, topV P r γ s = maxValue (topQ P r γ) s) ∧
  (∀ q : S × A → ℝ, (∃ B : ℝ, ∀ x, |q x| ≤ B) →
    (q = topQ P r γ ↔ solves P r γ q)) ∧
  (∀ f : S → A, (∀ s a, topQ P r γ (s,a) ≤ topQ P r γ (s,f s)) →
    let π := Kernel.deterministic f (measurable_of_countable f)
    (∀ s, stateValue P π r γ s = topV P r γ s) ∧
    (∀ x, actionValue P π r γ x = topQ P r γ x)) := by
  intro hr hγ hlt ha
  letI : Nonempty A := ha
  obtain ⟨v,q,f,c⟩ := candidate_exists P hr hγ hlt
  obtain ⟨hq,hv,hm⟩ := c.identify hr hγ hlt
  refine ⟨?_,?_,?_⟩
  · intro s
    rw [hq,hv,hm]
  · intro b hb
    constructor
    · intro h x
      rw [h,hq,hm]
      refine ⟨?_,(c.update x).symm⟩
      obtain ⟨B,hB⟩ := c.boundedV
      exact Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable B
        (Filter.Eventually.of_forall fun y => by simpa using hB y)
    · intro he
      obtain ⟨g,hg⟩ := of_solves hb he
      exact (hg.identify hr hγ hlt).1.symm
  · intro g hg
    rw [hq] at hg
    have best (s : S) : q (s,g s) = v s :=
      le_antisymm (c.upper s _) ((c.best s).symm.trans_le (hg s (f s)))
    have cg : Candidate P r γ v q g := ⟨c.boundedV,c.boundedQ,c.update,best,c.upper⟩
    constructor
    · intro s
      rw [hv]
      exact (deterministic_consistency P g hr hγ hlt s).trans
        ((cg.stationary_action hr hγ hlt _).trans (best s))
    · intro x
      rw [hq]
      exact cg.stationary_action hr hγ hlt x

end BanditRLProof.DiscountedRL

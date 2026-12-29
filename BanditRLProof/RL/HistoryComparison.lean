import BanditRLProof.RL.OptimalCandidate

/-!
Lift the candidate to records by reading only the present pair. Averaging over
the next action gives an inequality for every policy and equality for a maximizer.
Compare this lifted return with the original stationary-chain implementation.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace BanditRLProof.DiscountedRL
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
  [Countable S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
  {P : Kernel (S × A) S} [IsMarkovKernel P] {r : S × A → ℝ} {γ : ℝ}
  {v : S → ℝ} {q : S × A → ℝ} {f : S → A}

omit [IsMarkovKernel P] in
theorem Candidate.draw_le (c : Candidate P r γ v q f) (π : Policy S A)
    (h : List (S × A)) (s : S) :
    (∫ y, q y.now ∂draw π h s) ≤ v s := by
  obtain ⟨B,hb⟩ := c.boundedQ
  have hi : Integrable (fun a => q (s,a)) (π h s : Measure A) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun a => by simpa using hb (s,a))
  change (∫ y, q y.now ∂(π h s : Measure A).map (fun a => (⟨h,s,a⟩ : Record S A))) ≤ _
  rw [integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  simpa using integral_mono hi (integrable_const (v s)) (c.upper s)

omit [IsMarkovKernel P] in
theorem Candidate.draw_best (c : Candidate P r γ v q f)
    (h : List (S × A)) (s : S) :
    (∫ y, q y.now ∂draw (fixedRule f) h s) = v s := by
  change (∫ y, q y.now ∂(Measure.dirac (f s)).map (fun a => (⟨h,s,a⟩ : Record S A))) = _
  rw [integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable, integral_dirac]
  exact c.best s

theorem Candidate.lift (c : Candidate P r γ v q f) (π : Policy S A) (z : Record S A) :
    (∫ y, q y.now ∂evolve P π z) =
      ∫ s, (∫ y, q y.now ∂draw π (z.now :: z.past) s) ∂P z.now := by
  obtain ⟨B,hb⟩ := c.boundedQ
  have hi : Integrable (fun y => q y.now) (evolve P π z) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun y => by simpa using hb y.now)
  exact Kernel.integral_comp (η := draw π (z.now :: z.past)) (κ := P) (a := z.now) hi

theorem Candidate.history_le (c : Candidate P r γ v q f) (π : Policy S A)
    (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1) :
    ∀ z, fromPoint (evolve P π) (fun y => r y.now) γ z ≤ q z.now := by
  obtain ⟨B,hb⟩ := c.boundedQ
  obtain ⟨C,hc⟩ := c.boundedV
  apply point_le_potential (evolve P π) (fun z => hr z.now) hγ hlt (fun z => hb z.now)
  intro z
  rw [c.lift, ← c.update z.now]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ hγ
  refine integral_mono ?_ ?_ (c.draw_le π _)
  · apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable B
    filter_upwards with s
    simpa using norm_integral_le_of_norm_le_const (μ := draw π (z.now :: z.past) s)
      (f := fun y => q y.now) (C := B)
      (Filter.Eventually.of_forall fun y => by simpa using hb y.now)
  · exact Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun s => by simpa using hc s)

theorem Candidate.history_best (c : Candidate P r γ v q f)
    (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1) :
    ∀ z, fromPoint (evolve P (fixedRule f)) (fun y => r y.now) γ z = q z.now := by
  obtain ⟨B,hb⟩ := c.boundedQ
  apply point_eq_potential (evolve P (fixedRule f)) (fun z => hr z.now) hγ hlt (fun z => hb z.now)
  intro z
  rw [c.lift]
  simp only [c.draw_best]
  exact c.update z.now

theorem historyV_average (π : Policy S A) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (hγ : 0 ≤ γ) (hlt : γ < 1) (s : S) :
    historyV P π r γ s =
      ∫ z, fromPoint (evolve P π) (fun y => r y.now) γ z ∂draw π [] s :=
  paths_average _ _ (pathReturn_integrable (measurable_of_countable _)
    (fun z : Record S A => hr z.now) hγ hlt _)

theorem Candidate.state_le (c : Candidate P r γ v q f) (π : Policy S A)
    (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1) (s : S) :
    historyV P π r γ s ≤ v s := by
  rw [historyV_average π hr hγ hlt]
  refine le_trans ?_ (c.draw_le π [] s)
  refine integral_mono ?_ ?_ (c.history_le π hr hγ hlt)
  · apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable ((1 - γ)⁻¹)
    filter_upwards with y
    have h := point_bounds (evolve P π) (fun z => hr z.now) hγ hlt y
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  · obtain ⟨B,hb⟩ := c.boundedQ
    exact Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun y => by simpa using hb y.now)

theorem Candidate.stationary_action (c : Candidate P r γ v q f)
    (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1) :
    ∀ x, actionValue P (Kernel.deterministic f (measurable_of_countable f)) r γ x = q x := by
  let π := Kernel.deterministic f (measurable_of_countable f)
  obtain ⟨B,hb⟩ := c.boundedQ
  apply point_eq_potential (transition P π) hr hγ hlt hb
  intro x
  have hi : Integrable q (transition P π x) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun y => by simpa using hb y)
  have h (s : S) : (∫ y, q y ∂choose π s) = v s := by
    rw [choose_apply, integral_map measurable_prodMk_left.aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    dsimp only [π]
    rw [Kernel.deterministic_apply, integral_dirac]
    exact c.best s
  rw [transition, Kernel.integral_comp (η := choose π) (κ := P) (a := x) hi]
  simp only [h]
  exact c.update x


theorem Candidate.state_best (c : Candidate P r γ v q f)
    (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1) (s : S) :
    historyV P (fixedRule f) r γ s = v s := by
  rw [historyV_average _ hr hγ hlt]
  simp only [c.history_best hr hγ hlt]
  exact c.draw_best [] s

end BanditRLProof.DiscountedRL

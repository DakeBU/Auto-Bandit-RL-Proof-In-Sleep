import BanditRLProof.RL.InitialOccupation

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 112–114.
Factor a time marginal into its state law and the policy. Sum the discounted state indicators and retain the policy factor even at zero state mass.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace BanditRLProof.PolicyGradient

theorem marginal_policy {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π]
    (μ : Measure S) [IsProbabilityMeasure μ] (t : ℕ) (s : S) (a : A) :
    let m := marginal (transition P π) (choose π ∘ₘ μ) t
    m.real {(s,a)} = (m.map Prod.fst).real {s} * (π s).real {a} := by
  classical
  intro m
  obtain ⟨ρ, hp, eq⟩ : ∃ ρ : Measure S, IsProbabilityMeasure ρ ∧ m = choose π ∘ₘ ρ := by
    unfold m
    cases t with
    | zero => exact ⟨μ, inferInstance, marginal_zero _ _⟩
    | succ n =>
      let η := marginal (transition P π) (choose π ∘ₘ μ) n
      haveI : IsProbabilityMeasure η := Measure.isProbabilityMeasure_map
        (measurable_pi_apply n).aemeasurable
      refine ⟨P ∘ₘ η, inferInstance, (marginal_succ _ _ n).trans ?_⟩
      exact (Measure.comp_assoc (μ := η) (κ := P) (η := choose π)).symm
  haveI := hp
  have mf : m.map Prod.fst = ρ := by
    rw [eq, Measure.map_comp _ _ measurable_fst]
    rw [← Kernel.fst_eq, DiscountedRL.choose, Kernel.fst_prod, Measure.id_comp]
  let b := ({(s,a)} : Set (S × A)).indicator (1 : S × A → ℝ)
  have hi (u : S) : (∫ z, b z ∂choose π u) = if u = s then (π s).real {a} else 0 := by
    rw [choose_apply, integral_map measurable_prodMk_left.aemeasurable
      (measurable_of_countable b).aestronglyMeasurable]
    by_cases he : u = s
    · subst u
      rw [if_pos rfl, ← integral_indicator_one (measurableSet_singleton a)]
      simp only [b, Set.indicator, Set.mem_singleton_iff, Prod.mk.injEq, true_and, Pi.one_apply]
    · simp [b, he]
  rw [mf, eq, ← integral_indicator_one (measurableSet_singleton (s,a))]
  change (∫ z, b z ∂choose π ∘ₘ ρ) = _
  rw [integral_after_kernel _ _ (table_integrable b _)]
  simp_rw [hi]
  rw [integral_fintype (table_integrable _ ρ)]
  simp [smul_eq_mul]

theorem discounted_state {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1) (s : S) :
    let ν := paths (transition P π) (choose π ∘ₘ μ)
    visits (planMass P γ μ π) s =
      (1-γ) * ∫ ω, pathReturn (fun x : S × A => ({s} : Set S).indicator 1 x.1) γ ω ∂ν := by
  classical
  intro ν
  let b := fun x : S × A => ({s} : Set S).indicator (1 : S → ℝ) x.1
  have hb (x) : b x ∈ Set.Icc 0 1 := eventPay_bounds {s} x.1
  change _ = (1-γ) * expected (transition P π) (choose π ∘ₘ μ) b γ
  rw [initial_objective P π μ γ hγ hlt b hb, (average_flow P π hγ hlt μ).2.2 b hb,
    mul_div_cancel₀ _ (sub_pos.mpr hlt).ne', Fintype.sum_prod_type]
  simp [b, Set.indicator, visits]

theorem discounted_factor {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1) (s : S) (a : A) :
    planMass P γ μ π (s,a) = visits (planMass P γ μ π) s * (π s).real {a} := by
  let K := transition P π
  let initLaw := choose π ∘ₘ μ
  let b := ({(s,a)} : Set (S × A)).indicator (1 : S × A → ℝ)
  let c := fun x : S × A => ({s} : Set S).indicator (1 : S → ℝ) x.1
  have hc (x) : c x ∈ Set.Icc 0 1 := eventPay_bounds {s} x.1
  have h (t) : (∫ x, b x ∂marginal K initLaw t) =
      (∫ x, c x ∂marginal K initLaw t) * (π s).real {a} := by
    have ha : (∫ x, c x ∂marginal K initLaw t) = ((marginal K initLaw t).map Prod.fst).real {s} := by
      rw [← integral_indicator_one (measurableSet_singleton s), integral_map
        measurable_fst.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
    rw [ha]
    unfold b
    rw [integral_indicator_one (measurableSet_singleton (s,a))]
    exact marginal_policy P π μ t s a
  rw [discounted_pair P π μ γ hγ hlt, discounted_state P π μ γ hγ hlt]
  change (1-γ) * expected K initLaw b γ = (1-γ) * expected K initLaw c γ * (π s).real {a}
  rw [← (expected_hasSum K initLaw (measurable_of_countable b) (eventPay_bounds {(s,a)}) hγ hlt).tsum_eq,
    ← (expected_hasSum K initLaw (measurable_of_countable c) hc hγ hlt).tsum_eq, mul_assoc, ← tsum_mul_right]
  congr 1
  exact tsum_congr fun t => by rw [h, mul_assoc]

end BanditRLProof.PolicyGradient

import BanditRLProof.RL.StationaryOccupancy
import BanditRLProof.RL.PlanningPrimal
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
Agarwal et al., June 27, 2026, pp. 16–17. Equations (1.9)–(1.11)
and Proposition 1.15. Test with singleton rewards to recover individual
cells from values. Zero rows require no division or support assumption.
-/

open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace BanditRLProof.DiscountedRL

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [Nonempty A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (γ : ℝ)

def startMass (π : Kernel S A) [IsMarkovKernel π] (s : S) (x : S × A) : ℝ :=
  (1-γ) * stateValue P π (({x} : Set (S × A)).indicator 1) γ s

def planMass (μ : Measure S) (π : Kernel S A) [IsMarkovKernel π] (x : S × A) : ℝ :=
  ∑ s, μ.real {s} * startMass P γ π s x

def visits (d : S × A → ℝ) (s : S) : ℝ := ∑ a, d (s,a)

def incoming (d : S × A → ℝ) (s : S) : ℝ :=
  ∑ x, (P x).real {s} * d x

def inPoly (μ : Measure S) (d : S × A → ℝ) : Prop :=
  (∀ x, 0 ≤ d x) ∧
    ∀ s, visits d s = (1-γ) * μ.real {s} + γ * incoming P d s

end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π] {γ : ℝ}

omit [Fintype S] [Fintype A] in
/-- Equation (1.9). Time zero includes the first sampled action. -/
theorem start_series (hγ : 0 ≤ γ) (hlt : γ < 1) (s : S) (x : S × A) :
    startMass P γ π s x = (1-γ) * ∑' t : ℕ, γ^t *
      (marginal (transition P π) (choose π s) t).real {x} := by
  rw [startMass,stateValue,← (expected_hasSum _ _ (measurable_one.indicator
    (measurableSet_singleton x)) (eventPay_bounds {x}) hγ hlt).tsum_eq]
  simp only [integral_indicator_one (measurableSet_singleton x)]

theorem start_moment (hγ : 0 ≤ γ) (hlt : γ < 1) (s : S) {r : S × A → ℝ}
    (hr : ∀ x, r x ∈ Set.Icc 0 1) :
    ∑ x, startMass P γ π s x * r x = (1-γ) * stateValue P π r γ s := by
  let ν := marginal (transition P π) (choose π s)
  have h (x : S × A) :
      HasSum (fun t => (1-γ) * (γ^t * (ν t).real {x}) * r x)
        (startMass P γ π s x * r x) := by
    have hs := expected_hasSum (transition P π) (choose π s)
      (measurable_one.indicator (measurableSet_singleton x)) (eventPay_bounds {x}) hγ hlt
    simp only [integral_indicator_one (measurableSet_singleton x)] at hs
    exact (hs.mul_left (1-γ)).mul_right (r x)
  have hsum := hasSum_sum (s := univ) (fun x _ => h x)
  apply hsum.unique
  have hs := (expected_hasSum (transition P π) (choose π s) (measurable_of_countable r)
    hr hγ hlt).mul_left (1-γ)
  convert hs using 1
  funext t
  change (∑ x, (1-γ) * (γ^t * (ν t).real {x}) * r x) = (1-γ) * (γ^t * ∫ x, r x ∂ν t)
  rw [integral_fintype (table_integrable r (ν t))]
  simp only [smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem start_unit (hγ : 0 ≤ γ) (hlt : γ < 1) (s : S) :
    (∀ x, 0 ≤ startMass P γ π s x) ∧ (∑ x, startMass P γ π s x) = 1 := by
  constructor
  · intro x
    rw [start_series P π hγ hlt]
    exact mul_nonneg (sub_nonneg.mpr hlt.le) (tsum_nonneg fun t =>
      mul_nonneg (pow_nonneg hγ _) measureReal_nonneg)
  have h := start_moment P π hγ hlt s (r := fun _ => 1) (by simp)
  simp only [mul_one,stateValue] at h
  rw [h,← (expected_hasSum _ _ measurable_const (r := fun _ => 1)
    (by simp) hγ hlt).tsum_eq]
  simp only [integral_const,probReal_univ,one_smul,mul_one]
  rw [tsum_geometric_of_lt_one hγ hlt,mul_inv_cancel₀ (sub_pos.mpr hlt).ne']

end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π] {γ : ℝ}

theorem state_test (hγ : 0 ≤ γ) (hlt : γ < 1) (s y : S) :
    let a := fun x : S × A => ({y} : Set S).indicator (1 : S → ℝ) x.1
    let b := fun x => (P x).real {y}
    stateValue P π a γ s = (Measure.dirac s).real {y} + γ * stateValue P π b γ s := by
  intro a b
  let K := transition P π
  let μ := choose π s
  have ha (x) : a x ∈ Set.Icc 0 1 := eventPay_bounds {y} x.1
  have hb (x) : b x ∈ Set.Icc 0 1 := ⟨measureReal_nonneg,by
    simpa [b] using measureReal_mono (μ := P x) (Set.subset_univ {y})⟩
  have h (t : S) : (∫ x, a x ∂choose π t) = ({y} : Set S).indicator (1 : S → ℝ) t := by
    rw [choose_apply,integral_map measurable_prodMk_left.aemeasurable
      (measurable_of_countable a).aestronglyMeasurable]
    simp [a]
  have hi (x) : (∫ z, a z ∂K x) = b x := by
    rw [show K = choose π ∘ₖ P from rfl,
      Kernel.integral_comp (η := choose π) (κ := P) (a := x) (table_integrable a (K x))]
    simp only [h,integral_indicator_one (measurableSet_singleton y),b]
  have shift : expected K (K ∘ₘ μ) a γ = expected K μ b γ := by
    rw [← (expected_hasSum K _ (measurable_of_countable _) ha hγ hlt).tsum_eq,
      ← (expected_hasSum K μ (measurable_of_countable _) hb hγ hlt).tsum_eq]
    apply tsum_congr
    intro t
    rw [← marginal_shift, marginal_succ,
      integral_after_kernel _ _ (table_integrable a _)]
    simp only [hi]
  change expected K μ a γ = _ + γ * expected K μ b γ
  rw [expected_step K μ (measurable_of_countable _) ha hγ hlt,shift,h s,
    ← integral_indicator_one (measurableSet_singleton y),integral_dirac]

/-- Equation (1.10). Separate time zero before shifting the remaining path. -/
theorem start_flow (hγ : 0 ≤ γ) (hlt : γ < 1) (s y : S) :
    visits (startMass P γ π s) y =
      (1-γ) * (Measure.dirac s).real {y} + γ * incoming P (startMass P γ π s) y := by
  classical
  let a := fun x : S × A => ({y} : Set S).indicator (1 : S → ℝ) x.1
  let b := fun x => (P x).real {y}
  have ha (x) : a x ∈ Set.Icc 0 1 := eventPay_bounds {y} x.1
  have hb (x) : b x ∈ Set.Icc 0 1 := ⟨measureReal_nonneg,by
    simpa [b] using measureReal_mono (μ := P x) (Set.subset_univ {y})⟩
  have h1 : visits (startMass P γ π s) y = (1-γ) * stateValue P π a γ s := by
    rw [← start_moment P π hγ hlt s ha]
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp [a,Set.indicator,visits]
  have h2 : incoming P (startMass P γ π s) y = (1-γ) * stateValue P π b γ s := by
    rw [← start_moment P π hγ hlt s hb]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h1,h2]
  have ht : stateValue P π a γ s =
      (Measure.dirac s).real {y} + γ * stateValue P π b γ s := state_test P π hγ hlt s y
  rw [ht]
  ring

end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π] {γ : ℝ}

/-- Equation (1.11), unit mass and the normalized return formula. -/
theorem average_flow (hγ : 0 ≤ γ) (hlt : γ < 1) (μ : Measure S) [IsProbabilityMeasure μ] :
    inPoly P γ μ (planMass P γ μ π) ∧ (∑ x, planMass P γ μ π x) = 1 ∧
    ∀ r : S × A → ℝ, (∀ x, r x ∈ Set.Icc 0 1) →
      primalCost μ (stateValue P π r γ) = (∑ x, planMass P γ μ π x * r x) / (1-γ) := by
  classical
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · intro x
    exact sum_nonneg fun s _ => mul_nonneg measureReal_nonneg ((start_unit P π hγ hlt s).1 x)
  · intro y
    have ho : visits (planMass P γ μ π) y =
        ∑ s, μ.real {s} * visits (startMass P γ π s) y := by
      simp only [visits,planMass,Finset.mul_sum]
      exact Finset.sum_comm
    have hi : incoming P (planMass P γ μ π) y =
        ∑ s, μ.real {s} * incoming P (startMass P γ π s) y := by
      simp only [incoming,planMass,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun s _ => sum_congr rfl fun x _ => mul_left_comm _ _ _
    rw [ho,hi]
    simp only [start_flow P π hγ hlt,mul_add,Finset.sum_add_distrib]
    congr 1
    · have hd (s : S) : (Measure.dirac s).real {y} = if s = y then 1 else 0 := by
        by_cases h : s = y <;> simp [Measure.real,h]
      simp [hd,mul_comm]
    · rw [Finset.mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · have hc : ∑ s, μ.real {s} = 1 := by
      simp
    simp only [planMass]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,(start_unit P π hγ hlt _).2,mul_one]
    exact hc
  · intro r hr
    rw [eq_div_iff (sub_pos.mpr hlt).ne']
    simp only [planMass,Finset.sum_mul,primalCost]
    rw [Finset.sum_comm (s := (univ : Finset (S × A)))]
    apply sum_congr rfl
    intro s _
    simp_rw [mul_assoc,← Finset.mul_sum,start_moment P π hγ hlt s hr]
    ring

end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]

theorem disintegrate_table [Nonempty A] (d : S × A → ℝ) (hd : ∀ x, 0 ≤ d x) :
    ∃ π : Kernel S A, IsMarkovKernel π ∧
      ∀ s a, d (s,a) = visits d s * (π s).real {a} := by
  classical
  have row (s : S) : ∃ μ : Measure A, IsProbabilityMeasure μ ∧
      ∀ a, d (s,a) = visits d s * μ.real {a} := by
    have hn : 0 ≤ visits d s := sum_nonneg fun a _ => hd (s,a)
    rcases hn.eq_or_lt with h|h
    · obtain ⟨a⟩ := ‹Nonempty A›
      refine ⟨Measure.dirac a,inferInstance,?_⟩
      intro b
      have hb : d (s,b) ≤ visits d s :=
        single_le_sum (f := fun c => d (s,c)) (fun c _ => hd (s,c)) (mem_univ b)
      rw [← h,zero_mul]
      exact le_antisymm (hb.trans h.ge) (hd _)
    · let p := fun a => ENNReal.ofReal (d (s,a) / visits d s)
      have hp : ∑ a, p a = 1 := by
        unfold p
        rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => div_nonneg (hd (s,a)) hn),
          ← Finset.sum_div,show (∑ a, d (s,a)) = visits d s from rfl,
          div_self h.ne',ENNReal.ofReal_one]
      refine ⟨(PMF.ofFintype p hp).toMeasure,inferInstance,?_⟩
      intro a
      rw [Measure.real,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
        PMF.ofFintype_apply]
      unfold p
      rw [ENNReal.toReal_ofReal (div_nonneg (hd _) hn),mul_div_cancel₀ _ h.ne']
  choose law prob hd' using row
  let π : Kernel S A := ⟨law,measurable_of_countable law⟩
  exact ⟨π,⟨prob⟩,hd'⟩

end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π] {γ : ℝ}

omit [MeasurableSingletonClass A] in
theorem flow_weight {μ : Measure S} {d : S × A → ℝ} (hd : inPoly P γ μ d) (v : S → ℝ) :
    ∑ x, d x * v x.1 = (1-γ) * primalCost μ v + γ * ∑ x, d x * (∫ s, v s ∂P x) := by
  have he : (∑ x, d x * (∫ s, v s ∂P x)) = ∑ s, incoming P d s * v s := by
    simp only [fun x => integral_fintype (table_integrable v (P x)), smul_eq_mul,
      incoming, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun x _ => by ring
  rw [he,Fintype.sum_prod_type,primalCost,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  change ∑ a, d (s,a) * v s = _
  rw [← Finset.sum_mul,show (∑ a, d (s,a)) = visits d s from rfl,hd.2 s]
  ring

theorem flow_objective (hγ : 0 ≤ γ) (hlt : γ < 1) {μ : Measure S} {d : S × A → ℝ}
    (hd : inPoly P γ μ d) (hw : ∀ s a, d (s,a) = visits d s * (π s).real {a})
    {r : S × A → ℝ} (hr : ∀ x, r x ∈ Set.Icc 0 1) :
    ∑ x, d x * r x = (1-γ) * primalCost μ (stateValue P π r γ) := by
  obtain ⟨hv,hq⟩ := stationary_consistency P π hr hγ hlt
  have he : (∑ x, d x * actionValue P π r γ x) = ∑ x, d x * stateValue P π r γ x.1 := by
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => ?_
    change _ = ∑ a, d (s,a) * stateValue P π r γ s
    rw [← Finset.sum_mul,show (∑ a, d (s,a)) = visits d s from rfl,hv s,
      integral_fintype (table_integrable _ (π s)), Finset.mul_sum]
    exact sum_congr rfl fun a _ => by rw [hw s a,smul_eq_mul,mul_assoc]
  apply add_right_cancel (b := γ * ∑ x, d x * (∫ s, stateValue P π r γ s ∂P x))
  rw [← flow_weight P hd,← he,Finset.mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by rw [hq x]; ring

/-- Any policy that realizes the row proportions reproduces the full table. -/
theorem flow_identify (hγ : 0 ≤ γ) (hlt : γ < 1) {μ : Measure S} [IsProbabilityMeasure μ]
    {d : S × A → ℝ} (hd : inPoly P γ μ d)
    (hw : ∀ s a, d (s,a) = visits d s * (π s).real {a}) :
    planMass P γ μ π = d := by
  classical
  funext x
  have h := flow_objective P π hγ hlt hd hw (eventPay_bounds {x})
  have he := (eq_div_iff (sub_pos.mpr hlt).ne').mp
    ((average_flow P π hγ hlt μ).2.2 _ (eventPay_bounds {x}))
  rw [mul_comm] at he
  rw [← h] at he
  simpa [Set.indicator] using he.symm

/-- Proposition 1.15. A stationary randomized policy realizes every feasible table. -/
theorem poly_iff [Nonempty A] (hγ : 0 ≤ γ) (hlt : γ < 1) (μ : Measure S)
    [IsProbabilityMeasure μ] (d : S × A → ℝ) :
    inPoly P γ μ d ↔ ∃ π : Kernel S A, ∃ _ : IsMarkovKernel π, planMass P γ μ π = d := by
  constructor
  · intro hd
    obtain ⟨π,hπ,hw⟩ := disintegrate_table d hd.1
    exact ⟨π,hπ,flow_identify P π hγ hlt hd hw⟩
  · rintro ⟨π,hπ,rfl⟩
    exact (average_flow P π hγ hlt μ).1

end

end BanditRLProof.DiscountedRL

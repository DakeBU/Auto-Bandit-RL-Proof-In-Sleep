import BanditRLProof.RL.PlanningFlow
import BanditRLProof.RL.HistoryComparison

/-!
Agarwal et al., June 27, 2026, p. 19. Equation (1.12) for finite tables and Lemma 1.16 for stationary policies. A history-dependent baseline gives a distinct counterexample.
-/

open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace BanditRLProof.DiscountedRL

section
variable {X : Type*} [Fintype X] {γ : ℝ}

/-- Expand the discounted path sum in singleton indicators before integrating. -/
theorem path_basis (hγ : 0 ≤ γ) (hlt : γ < 1) (f : X → ℝ) (ω : ℕ → X) :
    pathReturn f γ ω = ∑ x, pathReturn (({x} : Set X).indicator 1) γ ω * f x := by
  classical
  have hs (x : X) := ((pathReturn_summable (eventPay_bounds {x}) hγ hlt ω).hasSum).mul_right (f x)
  have he := hasSum_sum (s := univ) (fun x _ => hs x)
  unfold pathReturn
  rw [← he.tsum_eq]
  apply tsum_congr
  intro n
  simp [Set.indicator]

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π]

theorem signed_moment (hγ : 0 ≤ γ) (hlt : γ < 1) (s : S) (f : S × A → ℝ) :
    ∑ x, startMass P γ π s x * f x = (1-γ) * stateValue P π f γ s := by
  let ν := paths (transition P π) (choose π s)
  have hi (x : S × A) := (pathReturn_integrable (measurable_one.indicator
    (measurableSet_singleton x)) (eventPay_bounds {x}) hγ hlt ν).mul_const (f x)
  change _ = (1-γ) * ∫ ω, pathReturn f γ ω ∂ν
  simp_rw [path_basis hγ hlt f]
  rw [integral_finset_sum _ (fun x _ => hi x),mul_sum]
  apply sum_congr rfl
  intro x _
  rw [integral_mul_const, startMass, mul_assoc]
  rfl

/-- Equation (1.12) for an arbitrary real table, including signed advantages. -/
theorem signed_results :
  0 ≤ γ → γ < 1 → ∀ (μ : Measure S) [IsProbabilityMeasure μ] (f : S × A → ℝ),
    primalCost μ (stateValue P π f γ) = (∑ x, planMass P γ μ π x * f x) / (1-γ) := by
  intro hγ hlt μ _ f
  rw [eq_div_iff (sub_pos.mpr hlt).ne']
  simp only [planMass,Finset.sum_mul,primalCost]
  rw [Finset.sum_comm (s := (univ : Finset (S × A)))]
  apply sum_congr rfl
  intro s _
  simp_rw [mul_assoc,← Finset.mul_sum,signed_moment P π hγ hlt s f]
  ring
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (r : S × A → ℝ) (γ : ℝ)
    (μ : Measure S) (π : Kernel S A) [IsMarkovKernel π]

def advantage (ρ : Kernel S A) [IsMarkovKernel ρ] (x : S × A) :=
  actionValue P ρ r γ x - stateValue P ρ r γ x.1

/-- Advantage defined from empty history with the initial pair retained for continuation. -/
def initialAdv (ρ : Policy S A) (x : S × A) :=
  historyQ P ρ r γ x - historyV P ρ r γ x.1

def generalBaseline : Prop :=
  ∀ ρ : Policy S A,
    primalCost μ (stateValue P π r γ) - primalCost μ (historyV P ρ r γ) =
      (∑ x, planMass P γ μ π x * initialAdv P r γ ρ x) / (1-γ)

/-- Choose false on the initial draw and true after any past pair. -/
def delayed : Policy Unit Bool :=
  fun h _ => ⟨Measure.dirac (if h = [] then false else true),inferInstance⟩
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (r : S × A → ℝ) (γ : ℝ)
    (μ : Measure S) (π : Kernel S A) [IsMarkovKernel π]

/-- Lemma 1.16 for stationary randomized policies on finite spaces. -/
theorem stationary_difference (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    [IsProbabilityMeasure μ] (ρ : Kernel S A) [IsMarkovKernel ρ] :
    primalCost μ (stateValue P π r γ) - primalCost μ (stateValue P ρ r γ) =
      (∑ x, planMass P γ μ π x * advantage P r γ ρ x) / (1-γ) := by
  obtain ⟨hd,_,hv⟩ := average_flow P π hγ hlt μ
  have hflow := flow_weight P hd (stateValue P ρ r γ)
  have hq := (stationary_consistency P ρ hr hγ hlt).2
  have hpos : 0 < 1-γ := sub_pos.mpr hlt
  rw [hv r hr]
  simp only [advantage,hq,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,hflow]
  have he :
      (∑ x, planMass P γ μ π x * (γ * ∫ s, stateValue P ρ r γ s ∂P x)) =
        γ * ∑ x, planMass P γ μ π x * (∫ s, stateValue P ρ r γ s ∂P x) := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [he]
  field_simp
  ring
end

section
variable (K : Kernel (Unit × Bool) Unit) [IsMarkovKernel K] (b : Unit × Bool → ℝ)

theorem delayed_draw (h : List (Unit × Bool)) (s : Unit) :
    draw delayed h s = Measure.dirac (⟨h,s,if h = [] then false else true⟩ : Record Unit Bool) := by
  change (Measure.dirac (if h = [] then false else true)).map
    (fun a => (⟨h,s,a⟩ : Record Unit Bool)) = _
  exact Measure.map_dirac' (measurable_of_countable _) _

theorem delayed_pair (hk : ∀ x, K x = Measure.dirac ()) (hb : ∀ x, b x = if x.2 then 1 else 0) :
    ∀ x, historyQ K delayed b (1/2) x = b x + 1 := by
  let q (z : Record Unit Bool) := b z.now + 1
  have hr (z : Record Unit Bool) : b z.now ∈ Set.Icc (0:ℝ) 1 := by
    rw [hb]
    split <;> simp
  have hq (z : Record Unit Bool) : |q z| ≤ 2 := by
    unfold q
    exact abs_le.mpr ⟨by linarith [(hr z).1],by linarith [(hr z).2]⟩
  have he (z : Record Unit Bool) : b z.now + 1/2 * (∫ y, q y ∂evolve K delayed z) = q z := by
    have hi : Integrable q (evolve K delayed z) :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 2
        (Filter.Eventually.of_forall fun w => by simpa using hq w)
    have hstep : (∫ y, q y ∂evolve K delayed z) =
        ∫ s, (∫ y, q y ∂draw delayed (z.now :: z.past) s) ∂K z.now :=
      Kernel.integral_comp (η := draw delayed (z.now :: z.past)) (κ := K) (a := z.now) hi
    rw [hstep,hk,integral_dirac,delayed_draw,integral_dirac]
    simp [q,hb]
    ring
  intro x
  exact point_eq_potential (evolve K delayed) (r := fun z => b z.now)
    hr (by norm_num) (by norm_num) hq he ⟨[],x⟩

theorem delayed_value (hk : ∀ x, K x = Measure.dirac ()) (hb : ∀ x, b x = if x.2 then 1 else 0) :
    historyV K delayed b (1/2) () = 1 := by
  unfold historyV
  rw [delayed_draw]
  change historyQ K delayed b (1/2) ((),false) = 1
  rw [delayed_pair K b hk hb, hb]
  simp
end

section
/-- The initial advantage cannot compare all history-dependent baselines, even on a singleton state. -/
theorem contrast_results :
  ∀ (K : Kernel (Unit × Bool) Unit) [IsMarkovKernel K] (b : Unit × Bool → ℝ),
    (∀ x, K x = Measure.dirac ()) → (∀ x, b x = if x.2 then 1 else 0) →
    let σ := Kernel.deterministic (fun _ : Unit => false) measurable_const
    let ν := Measure.dirac ()
    stateValue K σ b (1/2) () = 0 ∧
    historyV K delayed b (1/2) () = 1 ∧
    historyQ K delayed b (1/2) ((),false) = 1 ∧
    (∑ x, planMass K (1/2) ν σ x * initialAdv K b (1/2) delayed x) = 0 ∧
    ¬ generalBaseline K b (1/2) ν σ := by
  intro K hK b hk hb σ ν
  have hr (x) : b x ∈ Set.Icc (0:ℝ) 1 := by
    rw [hb]
    split <;> simp
  have hγ : (0:ℝ) ≤ 1/2 := by norm_num
  have hlt : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨hv,hq⟩ := stationary_consistency K σ hr hγ hlt
  have h0 : stateValue K σ b (1/2) () = 0 := by
    have he := hv ()
    have hf := hq ((),false)
    rw [hk,integral_dirac,hb] at hf
    simp only [Bool.false_eq_true, if_false] at hf
    dsimp only [σ] at he hf ⊢
    rw [Kernel.deterministic_apply,integral_dirac] at he
    linarith
  have h1 := delayed_value K b hk hb
  have h2 : historyQ K delayed b (1/2) ((),false) = 1 := by
    rw [delayed_pair K b hk hb,hb]
    simp
  have ha (x) : initialAdv K b (1/2) delayed x = b x := by
    rw [initialAdv, delayed_pair K b hk hb,show x.1 = () from rfl,h1]
    ring
  have hzero : primalCost ν (stateValue K σ b (1/2)) = 0 := by
    rw [primalCost, Fintype.sum_unique]
    change ν.real {()} * stateValue K σ b (1/2) () = 0
    rw [h0,mul_zero]
  have hone : primalCost ν (historyV K delayed b (1/2)) = 1 := by
    rw [primalCost, Fintype.sum_unique]
    change ν.real {()} * historyV K delayed b (1/2) () = 1
    rw [h1,mul_one]
    change (Measure.dirac ()).real {()} = 1
    rw [Measure.real,Measure.dirac_apply' _ (MeasurableSet.singleton ())]
    simp
  haveI : IsProbabilityMeasure ν := by unfold ν; infer_instance
  have hsum : (∑ x, planMass K (1/2) ν σ x * initialAdv K b (1/2) delayed x) = 0 := by
    simp_rw [ha]
    have he := (average_flow K σ hγ hlt ν).2.2 b hr
    rw [hzero] at he
    exact (div_eq_iff (sub_pos.mpr hlt).ne').mp he.symm |>.trans (zero_mul _)
  refine ⟨h0,h1,h2,hsum,?_⟩
  intro hall
  have he := hall delayed
  rw [hzero,hone,hsum] at he
  norm_num at he
end

end BanditRLProof.DiscountedRL

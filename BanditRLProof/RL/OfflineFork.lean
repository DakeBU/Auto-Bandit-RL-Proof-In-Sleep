import BanditRLProof.RL.DiscountedOptimality
import Mathlib.MeasureTheory.Constructions.Pi
/-!
Agarwal et al., June 27, 2026, Proposition 4.6 (printed p. 57).
We replace the one-state example by an irreversible first choice. Even if
later actions use rewards to identify the model, they cannot undo the choice.
Both models have a point initial law at zero. Each learner uses the same
first action law given the same data and seed. Later actions may differ.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace BanditRLProof.DiscountedRL.OfflineFork

/-- State-action pair, deterministic reward and successor. -/
abbrev Row := (Fin 3 × Bool) × ℝ × Fin 3

/-- At the root read the action. Else read the absorbing state. -/
def lane (x : Fin 3 × Bool) : Bool :=
  if x.1 = 0 then x.2 else decide (x.1 = 2)

/-- Enter or remain in the selected absorbing state. -/
def nextState (x : Fin 3 × Bool) : Fin 3 :=
  if lane x then 2 else 1

/-- Both models share this deterministic transition. -/
def transition : Kernel (Fin 3 × Bool) (Fin 3) :=
  Kernel.deterministic nextState (measurable_of_countable _)

/-- The successor of every pair has a probability law. -/
instance transition_markov : IsMarkovKernel transition := by
  unfold transition
  infer_instance

/-- The safe branch pays one half. The hidden branch pays the model bit. -/
def payoff (m : Bool) (x : Fin 3 × Bool) : ℝ :=
  if lane x then (if m then 1 else 0) else 1/2

/-- The log only covers the safe action at the root. -/
def sampleLaw : Measure (Fin 3 × Bool) := Measure.dirac (0,false)

/-- Product law of full rows, including reward and successor. -/
def observations (m : Bool) (n : ℕ) : Measure (Fin n → Row) :=
  Measure.pi fun _ : Fin n => sampleLaw.map (fun x => (x,payoff m x,nextState x))

/-- Expected value loss over the complete log and an independent random seed. -/
def risk {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (γ : ℝ) (n : ℕ)
    (A : (Fin n → Row) → Ω → Bool → Policy (Fin 3) Bool) (m : Bool) : ℝ :=
  ∫ d, ∫ ω, topV transition (payoff m) γ 0 -
    historyV transition (A d ω m) (payoff m) γ 0 ∂μ ∂observations m n

section
/-- The finite product of identical point masses is itself a point mass, even for no rows. -/
theorem constant_sample (n : ℕ) (z : Row) :
    Measure.pi (fun _ : Fin n => Measure.dirac z) = Measure.dirac (fun _ => z) := by
  let M := Measure.pi (fun _ : Fin n => Measure.dirac z)
  let d := fun _ : Fin n => z
  have h : M {d} = 1 := by simp [M,Measure.pi_singleton,d]
  haveI : IsProbabilityMeasure M := by unfold M; infer_instance
  change M = Measure.dirac d
  ext s hs
  rw [Measure.dirac_apply' _ hs]
  by_cases hd : d ∈ s
  · simpa [hd] using le_antisymm (show M s ≤ 1 from prob_le_one)
      (h.symm.le.trans (measure_mono (Set.singleton_subset_iff.mpr hd)))
  · have hz : M {d}ᶜ = 0 := by rw [measure_compl (measurableSet_singleton d) (by simp),measure_univ,h,tsub_self]
    have he := measure_mono_null (show s ⊆ {d}ᶜ from fun x hx he => hd ((Set.mem_singleton_iff.mp he) ▸ hx)) hz
    simp [hd,he]

/-- Either parameter produces the same safe-action observation on every row. -/
theorem sample_point (m : Bool) (n : ℕ) :
    observations m n = Measure.dirac (fun _ => ((0,false),1/2,1)) := by
  unfold observations sampleLaw
  simp only [Measure.map_dirac]
  convert constant_sample n ((0,false),1/2,1) using 1

/-- Both rewards are bounded on the initial and absorbing states. -/
theorem payoff_range (m : Bool) (x : Fin 3 × Bool) : payoff m x ∈ Set.Icc (0:ℝ) 1 := by
  cases m <;> unfold payoff <;> split <;> norm_num

/-- Joint data law, missing action, reward range and deterministic transition. -/
theorem identical_data :
  ∀ n : ℕ, observations true n = observations false n ∧
    observations true n = Measure.dirac (fun _ => ((0,false),1/2,1)) ∧
    sampleLaw {(0,true)} = 0 ∧
    ∀ m x, payoff m x ∈ Set.Icc 0 1 ∧ transition x = Measure.dirac (nextState x) := by
  intro n
  refine ⟨(sample_point true n).trans (sample_point false n).symm,sample_point true n,?_,?_⟩
  · simp [sampleLaw]
  · intro m x
    exact ⟨payoff_range m x,Kernel.deterministic_apply _ _⟩
end

section
/-- Once the first action chooses a branch, no later action changes its reward. -/
theorem locked (m : Bool) (x : Fin 3 × Bool) (a : Bool) :
    payoff m (nextState x,a) = payoff m x := by
  unfold nextState
  cases h : lane x <;> simp only [payoff,h] <;> rfl

/-- The scaled reward is a bounded value candidate for either model. -/
theorem scaled_bound (m : Bool) {γ : ℝ} (hlt : γ < 1) (x : Fin 3 × Bool) :
    |payoff m x * (1-γ)⁻¹| ≤ (1-γ)⁻¹ := by
  have h := (inv_pos.mpr (sub_pos.mpr hlt)).le
  rw [abs_of_nonneg (mul_nonneg (payoff_range m x).1 h)]
  exact mul_le_of_le_one_left h (payoff_range m x).2

/-- The next record has exactly the same scaled reward even under a history-dependent policy. -/
theorem locked_average (m : Bool) {γ : ℝ} (hlt : γ < 1) (π : Policy (Fin 3) Bool)
    (z : Record (Fin 3) Bool) :
    (∫ y, payoff m y.now * (1-γ)⁻¹ ∂evolve transition π z) = payoff m z.now * (1-γ)⁻¹ := by
  let q := fun y : Record (Fin 3) Bool => payoff m y.now * (1-γ)⁻¹
  have h : Integrable q (evolve transition π z) := by
    apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable ((1-γ)⁻¹)
    filter_upwards with y
    exact (Real.norm_eq_abs _).le.trans (scaled_bound m hlt y.now)
  have he : (∫ y, q y ∂evolve transition π z) =
      ∫ s, (∫ y, q y ∂draw π (z.now :: z.past) s) ∂transition z.now :=
    Kernel.integral_comp (η := draw π (z.now :: z.past)) (κ := transition) (a := z.now) h
  rw [show (fun y : Record (Fin 3) Bool => payoff m y.now * (1-γ)⁻¹) = q from rfl,he,
    ((identical_data 0).2.2.2 m z.now).2,integral_dirac]
  let past := z.now :: z.past
  change (∫ y, q y ∂(π past (nextState z.now) : Measure Bool).map
    (fun a => (⟨past,nextState z.now,a⟩ : Record (Fin 3) Bool))) = _
  rw [integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  simp only [q,locked,integral_const,probReal_univ,one_smul]

/-- The value given a state and an action is their reward at every discounted date. -/
theorem locked_value (m : Bool) {γ : ℝ} (hγ : 0 < γ) (hlt : γ < 1)
    (π : Policy (Fin 3) Bool) (z : Record (Fin 3) Bool) :
    fromPoint (evolve transition π) (fun y => payoff m y.now) γ z =
      payoff m z.now * (1-γ)⁻¹ := by
  apply point_eq_potential (evolve transition π) (q := fun y => payoff m y.now * (1-γ)⁻¹)
    (fun y => payoff_range m y.now) hγ.le hlt (fun y => scaled_bound m hlt y.now) _ z
  intro y
  rw [locked_average m hlt π y]
  have hp := sub_pos.mpr hlt
  field_simp
  ring

/-- All dependence on the policy reduces to its initial action law. -/
theorem initial_value :
  ∀ (γ : ℝ), 0 < γ → γ < 1 → ∀ (m : Bool) (π : Policy (Fin 3) Bool),
    historyV transition π (payoff m) γ 0 =
      ∫ a, payoff m (0,a) * (1-γ)⁻¹ ∂(π [] 0 : Measure Bool) := by
  intro γ hγ hlt m π
  rw [historyV_average π (payoff_range m) hγ.le hlt]
  simp_rw [locked_value m hγ hlt π]
  change (∫ y, payoff m y.now * (1-γ)⁻¹ ∂(π [] 0 : Measure Bool).map
    (fun a => (⟨[],0,a⟩ : Record (Fin 3) Bool))) = _
  rw [integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
end

section
/-- Initial action averaging is integrable for every probability law. -/
theorem scaled_integrable (ν : Measure Bool) [IsProbabilityMeasure ν] (m : Bool)
    {γ : ℝ} (hlt : γ < 1) :
    Integrable (fun a => payoff m (0,a) * (1-γ)⁻¹) ν := by
  apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable ((1-γ)⁻¹)
  filter_upwards with a
  exact (Real.norm_eq_abs _).le.trans (scaled_bound m hlt (0,a))

/-- Uniform bound used when taking expectations over the learner's random seed. -/
theorem hist_bound {γ : ℝ} (hγ : 0 < γ) (hlt : γ < 1)
    (m : Bool) (π : Policy (Fin 3) Bool) :
    ‖historyV transition π (payoff m) γ 0‖ ≤ (1-γ)⁻¹ := by
  rw [initial_value γ hγ hlt m π]
  refine (norm_integral_le_of_norm_le_const (C := (1-γ)⁻¹) ?_).trans (by rw [probReal_univ,mul_one])
  filter_upwards with a
  exact (Real.norm_eq_abs _).le.trans (scaled_bound m hlt (0,a))

/-- An informed rule chooses the model bit. No history policy improves on it. -/
theorem optimal_each {γ : ℝ} (hγ : 0 < γ) (hlt : γ < 1) (m : Bool) :
    topV transition (payoff m) γ 0 = payoff m (0,m) * (1-γ)⁻¹ ∧
    historyV transition (fixedRule (fun _ => m)) (payoff m) γ 0 =
      payoff m (0,m) * (1-γ)⁻¹ := by
  have he : historyV transition (fixedRule (fun _ => m)) (payoff m) γ 0 =
      payoff m (0,m) * (1-γ)⁻¹ := by
    rw [initial_value γ hγ hlt]
    exact integral_dirac _ _
  have hg : IsGreatest (Set.range (fun π => historyV transition π (payoff m) γ 0))
      (payoff m (0,m) * (1-γ)⁻¹) := by
    refine ⟨⟨fixedRule (fun _ => m),he⟩,?_⟩
    rintro _ ⟨π,rfl⟩
    dsimp only
    rw [initial_value γ hγ hlt]
    have hp : ∀ a, payoff m (0,a) * (1-γ)⁻¹ ≤ payoff m (0,m) * (1-γ)⁻¹ := by
      intro a
      apply mul_le_mul_of_nonneg_right _ (inv_pos.mpr (sub_pos.mpr hlt)).le
      cases m <;> cases a <;> norm_num [payoff,lane]
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono (scaled_integrable (π [] 0) m hlt)
        (integrable_const (payoff m (0,m) * (1-γ)⁻¹)) hp
  exact ⟨hg.csSup_eq,he⟩

/-- Exact optimal values and stationary optimizers against all history policies. -/
theorem best_value :
  ∀ (γ : ℝ), 0 < γ → γ < 1 →
    topV transition (payoff true) γ 0 = (1-γ)⁻¹ ∧
    topV transition (payoff false) γ 0 = (1-γ)⁻¹ / 2 ∧
    ∀ m, historyV transition (fixedRule (fun _ => m)) (payoff m) γ 0 =
      topV transition (payoff m) γ 0 := by
  intro γ hγ hlt
  refine ⟨?_,?_,fun m => (optimal_each hγ hlt m).2.trans (optimal_each hγ hlt m).1.symm⟩
  · rw [(optimal_each hγ hlt true).1]
    norm_num [payoff,lane]
  · rw [(optimal_each hγ hlt false).1]
    norm_num [payoff,lane]
    ring
end

section
/-- Matched first action laws suffice. All later choices can differ between models. -/
theorem paired_return {γ : ℝ} (hγ : 0 < γ) (hlt : γ < 1)
    (π ρ : Policy (Fin 3) Bool) (he : π [] 0 = ρ [] 0) :
    historyV transition π (payoff true) γ 0 +
      historyV transition ρ (payoff false) γ 0 = (1-γ)⁻¹ := by
  rw [initial_value γ hγ hlt,initial_value γ hγ hlt,he,
    ← integral_add (scaled_integrable (ρ [] 0) true hlt) (scaled_integrable (ρ [] 0) false hlt)]
  have ha : ∀ a, payoff true (0,a) * (1-γ)⁻¹ + payoff false (0,a) * (1-γ)⁻¹ = (1-γ)⁻¹ := by
    intro a
    cases a <;> norm_num [payoff,lane]
    ring
  simp only [ha,integral_const,probReal_univ,one_smul]

/-- The full offline risk reduces to a seed average at a single data set. -/
theorem risk_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (γ : ℝ) (n : ℕ)
    (A : (Fin n → Row) → Ω → Bool → Policy (Fin 3) Bool) (m : Bool) :
    risk μ γ n A m = ∫ ω, topV transition (payoff m) γ 0 -
      historyV transition (A (fun _ => ((0,false),1/2,1)) ω m) (payoff m) γ 0 ∂μ := by
  rw [risk,sample_point,integral_dirac]

/-- RL Proposition 4.6. With no coverage, increasing the log length cannot remove the loss. -/
theorem offline_lower :
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (γ : ℝ) (n : ℕ) (A : (Fin n → Row) → Ω → Bool → Policy (Fin 3) Bool),
    0 < γ → γ < 1 →
    (∀ d ω, A d ω true [] 0 = A d ω false [] 0) →
    (∀ d m, Measurable (fun ω => historyV transition (A d ω m) (payoff m) γ 0)) →
    risk μ γ n A true + risk μ γ n A false = (1-γ)⁻¹ / 2 ∧
      (1-γ)⁻¹ / 4 ≤ max (risk μ γ n A true) (risk μ γ n A false) := by
  intro Ω _ μ _ γ n A hγ hlt he hm
  let d : Fin n → Row := fun _ => ((0,false),1/2,1)
  have hi (m : Bool) : Integrable (fun ω => topV transition (payoff m) γ 0 -
      historyV transition (A d ω m) (payoff m) γ 0) μ := by
    apply (integrable_const _).sub
    apply Integrable.of_bound (hm d m).aestronglyMeasurable ((1-γ)⁻¹)
    filter_upwards with ω
    exact hist_bound hγ hlt m _
  have hs : risk μ γ n A true + risk μ γ n A false = (1-γ)⁻¹ / 2 := by
    rw [risk_eq,risk_eq,← integral_add (hi true) (hi false)]
    calc
      _ = ∫ _ : Ω, (1-γ)⁻¹ / 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards with ω
        rw [(best_value γ hγ hlt).1,(best_value γ hγ hlt).2.1]
        linarith [paired_return hγ hlt _ _ (he d ω)]
      _ = _ := by rw [integral_const,probReal_univ,one_smul]
  exact ⟨hs,by linarith [le_max_left (risk μ γ n A true) (risk μ γ n A false),
    le_max_right (risk μ γ n A true) (risk μ γ n A false)]⟩
end

section
/-- The usual single policy output is a special case of matched initial decisions. -/
theorem single_output {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (γ : ℝ) (n : ℕ) (A : (Fin n → Row) → Ω → Policy (Fin 3) Bool)
    (hγ : 0 < γ) (hlt : γ < 1)
    (hm : ∀ d m, Measurable (fun ω => historyV transition (A d ω) (payoff m) γ 0)) :
    (1-γ)⁻¹ / 4 ≤ max (risk μ γ n (fun d ω _ => A d ω) true)
      (risk μ γ n (fun d ω _ => A d ω) false) :=
  (offline_lower μ γ n (fun d ω _ => A d ω) hγ hlt (fun _ _ => rfl) hm).2

/-- A fair guess about the first action attains the bound in each model. -/
theorem fair_risk (μ : Measure Bool) [IsProbabilityMeasure μ]
    (hp : ∀ b, μ.real {b} = 1/2) {γ : ℝ} (hγ : 0 < γ) (hlt : γ < 1) (n : ℕ) (m : Bool) :
    risk μ γ n (fun _ b _ => fixedRule (fun _ => b)) m = (1-γ)⁻¹ / 4 := by
  have hv (b : Bool) : historyV transition (fixedRule (fun _ => b)) (payoff m) γ 0 =
      payoff m (0,b) * (1-γ)⁻¹ := by
    rw [initial_value γ hγ hlt]
    exact integral_dirac _ _
  rw [risk_eq,integral_fintype (Integrable.of_finite),Fintype.sum_bool,
    hp,hp,smul_eq_mul,smul_eq_mul,hv,hv,(optimal_each hγ hlt m).1]
  cases m <;> norm_num [payoff,lane] <;> ring
end

end BanditRLProof.DiscountedRL.OfflineFork

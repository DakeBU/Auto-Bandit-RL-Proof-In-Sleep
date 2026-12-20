import BanditRLProof.RL.StationaryValues

/-!
Compare discounted inequalities by iterating a uniform upper bound on the
difference. No state has to maximize the difference. Apply the comparison
to the true infinite-path return starting from each point.
-/

open MeasureTheory ProbabilityTheory Filter
noncomputable section
namespace BanditRLProof.DiscountedRL
variable {X : Type*} [MeasurableSpace X] (K : Kernel X X) [IsMarkovKernel K]
  {r : X → ℝ} {γ : ℝ}

theorem discounted_compare (hγ : 0 ≤ γ) (hlt : γ < 1) (p q : X → ℝ)
    (ip : ∀ x, Integrable p (K x)) (iq : ∀ x, Integrable q (K x))
    (C : ℝ) (hc : ∀ x, p x - q x ≤ C)
    (hp : ∀ x, p x ≤ r x + γ * ∫ y, p y ∂K x)
    (hq : ∀ x, r x + γ * (∫ y, q y ∂K x) ≤ q x) : ∀ x, p x ≤ q x := by
  have iter (n : ℕ) (x : X) : p x - q x ≤ γ ^ n * C := by
    induction n generalizing x with
    | zero => simpa using hc x
    | succ n ih =>
      have hi := integral_mono ((ip x).sub (iq x)) (integrable_const (γ ^ n * C)) ih
      simp only [Pi.sub_apply] at hi
      rw [integral_sub (ip x) (iq x)] at hi
      have h : (∫ y, p y ∂K x) - (∫ y, q y ∂K x) ≤ γ ^ n * C := by simpa using hi
      rw [pow_succ',mul_assoc]
      linarith [hp x,hq x,mul_le_mul_of_nonneg_left h hγ]
  intro x
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hγ hlt).mul_const C
  rw [zero_mul] at h
  exact sub_nonpos.mp (ge_of_tendsto h (Eventually.of_forall fun n => iter n x))

variable [Countable X] [MeasurableSingletonClass X]

def fromPoint (r : X → ℝ) (γ : ℝ) (x : X) := expected K (Measure.dirac x) r γ

theorem point_bounds (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (x : X) : fromPoint K r γ x ∈ Set.Icc 0 ((1 - γ)⁻¹) := by
  let ν := paths K (Measure.dirac x)
  have hi := pathReturn_integrable (measurable_of_countable r) hr hγ hlt ν
  change (∫ ω, pathReturn r γ ω ∂ν) ∈ Set.Icc _ _
  refine ⟨integral_nonneg fun ω => (pathReturn_bounds hr hγ hlt ω).1, ?_⟩
  simpa using integral_mono hi (integrable_const ((1 - γ)⁻¹))
    (fun ω => (pathReturn_bounds hr hγ hlt ω).2)

theorem point_step (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (x : X) : fromPoint K r γ x =
      r x + γ * ∫ y, fromPoint K r γ y ∂K x := by
  have hs : K ∘ₘ Measure.dirac x = K x := Measure.dirac_bind K.measurable x
  unfold fromPoint
  rw [expected_step K _ (measurable_of_countable r) hr hγ hlt,integral_dirac,hs]
  have h := paths_average K (K x)
    (pathReturn_integrable (measurable_of_countable r) hr hγ hlt (paths K (K x)))
  exact congrArg (fun a => r x + γ * a) h

end BanditRLProof.DiscountedRL

open MeasureTheory ProbabilityTheory
namespace BanditRLProof.DiscountedRL

variable {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
  (K : Kernel X X) [IsMarkovKernel K] {γ : ℝ} {r q : X → ℝ} {B : ℝ}

theorem point_integrable (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (x : X) : Integrable (fromPoint K r γ) (K x) := by
  apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable ((1 - γ)⁻¹)
  filter_upwards with y
  rw [Real.norm_of_nonneg (point_bounds K hr hγ hlt y).1]
  exact (point_bounds K hr hγ hlt y).2

theorem point_le_potential (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (hb : ∀ x, |q x| ≤ B) (hq : ∀ x, r x + γ * (∫ y, q y ∂K x) ≤ q x) :
    ∀ x, fromPoint K r γ x ≤ q x := by
  have hi (x : X) : Integrable q (K x) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun y => by simpa using hb y)
  refine discounted_compare K hγ hlt _ q (point_integrable K hr hγ hlt) hi
    ((1 - γ)⁻¹+B) ?_ (fun x => (point_step K hr hγ hlt x).le) hq
  intro x
  linarith [(point_bounds K hr hγ hlt x).2,(abs_le.mp (hb x)).1]

theorem point_eq_potential (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (hb : ∀ x, |q x| ≤ B) (hq : ∀ x, r x + γ * (∫ y, q y ∂K x) = q x) :
    ∀ x, fromPoint K r γ x = q x := by
  intro x
  apply le_antisymm (point_le_potential K hr hγ hlt hb (fun y => (hq y).le) x)
  have hi (y : X) : Integrable q (K y) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun z => by simpa using hb z)
  refine discounted_compare K hγ hlt q _ hi (point_integrable K hr hγ hlt)
    B ?_ (fun y => (hq y).ge) (fun y => (point_step K hr hγ hlt y).ge) x
  intro y
  exact (sub_le_self _ (point_bounds K hr hγ hlt y).1).trans (abs_le.mp (hb y)).2

end BanditRLProof.DiscountedRL

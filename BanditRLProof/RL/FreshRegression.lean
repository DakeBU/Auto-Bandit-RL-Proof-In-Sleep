import BanditRLProof.RL.RoundedDesign
import BanditRLProof.RL.FittedIteration

/-!
Agarwal et al., June 27, 2026, Theorem 3.2, printed pp. 40-41.
For any fixed bounded continuation with linear backup, take a fresh
batch from the product of the transition laws. For parameterized
continuations the joint success event is measurable even when the
feature image is uncountable.
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal
namespace BanditRLProof.FixedRegression
variable {X S T : Type*} {d n : ℕ} [MeasurableSpace S]

/-- Draw one independent successor for each row, including repeated inputs. -/
noncomputable def rowLaw (P : X → Measure S) (a : Fin n → X) :=
  Measure.pi (fun i => P (a i))

/-- Population response to a given continuation function. -/
noncomputable def backup (P : X → Measure S) (r : X → ℝ) (V : S → ℝ) (z : X) :=
  r z + ∫ y, V y ∂P z

/-- Fit a batch of immediate rewards plus observed successor values. -/
noncomputable def regStep (φ : X → Fin d → ℝ) (r : X → ℝ) (a : Fin n → X)
    (V : S → ℝ) (ω : Fin n → S) :=
  estimate (φ ∘ a) (fun i => r (a i) + V (ω i))

/-- Uniform squared residual bound for a single fitted update. -/
def accurate (φ : X → Fin d → ℝ) (P : X → Measure S) (r : X → ℝ) (a : Fin n → X)
    (V : S → ℝ) (ω : Fin n → S) (b : ℝ) : Prop :=
  ∀ z, (regStep φ r a V ω ⬝ᵥ φ z - backup P r V z)^2 ≤ b

/-- The finite product of the successor laws has total mass one. -/
instance rowLaw_probability (P : X → Measure S) [∀ z, IsProbabilityMeasure (P z)]
    (a : Fin n → X) : IsProbabilityMeasure (rowLaw P a) := by
  unfold rowLaw
  infer_instance

/-- Center each independent successor evaluation at its own expectation. -/
theorem fresh_noise (P : X → Measure S) [∀ z, IsProbabilityMeasure (P z)]
    (a : Fin n → X) (V : S → ℝ) (l : ℝ) (σ : ℝ≥0) (hm : Measurable V)
    (hb : ∀ y, V y ∈ Set.Icc l (l+2*σ)) :
    let ξ := fun i (ω : Fin n → S) => V (ω i) - ∫ y, V y ∂P (a i)
    iIndepFun ξ (rowLaw P a) ∧ ∀ i, HasSubgaussianMGF (ξ i) (σ^2) (rowLaw P a) := by
  constructor
  · exact iIndepFun_pi (μ := fun i => P (a i))
      (X := fun i y => V y - ∫ z, V z ∂P (a i)) (fun _ => (hm.sub measurable_const).aemeasurable)
  intro i
  have h := measurePreserving_eval (fun i => P (a i)) i
  have hi : (∫ ω : Fin n → S, V (ω i) ∂rowLaw P a) = ∫ y, V y ∂P (a i) := by
    rw [← h.map_eq, integral_map h.measurable.aemeasurable hm.aestronglyMeasurable]
    rfl
  have eq : (‖l + 2 * (σ:ℝ) - l‖₊ / 2) = σ := by
    ext
    simp
  have hg := hasSubgaussianMGF_of_mem_Icc (μ := rowLaw P a)
    (X := fun ω => V (ω i)) (hm.comp (measurable_pi_apply i)).aemeasurable
    (Filter.Eventually.of_forall fun ω => hb (ω i))
  rw [eq, hi] at hg
  exact hg

/-- Recover the linear backup from its values on the full rank rows. -/
theorem recover_mean (φ : X → Fin d → ℝ) (a : Fin n → X) (f : X → ℝ)
    (hn : 0 < n) (hg : IsUnit (moment (φ ∘ a))) (hf : ∃ θ, ∀ z, θ ⬝ᵥ φ z = f z) :
    ∀ z, estimate (φ ∘ a) (f ∘ a) ⬝ᵥ φ z = f z := by
  obtain ⟨θ,hθ⟩ := hf
  have hmin : IsMinOn (objective (φ ∘ a) (f ∘ a)) Set.univ θ := by
    intro v _
    change objective _ _ θ ≤ objective _ _ v
    simp [objective, hθ]
    apply Finset.sum_nonneg
    intro i _
    exact sq_nonneg _
  rw [← (fit_iff _ _ hn hg θ).mp hmin]
  exact hθ

/-- The inverse update depends measurably on the finite response vector. -/
theorem measurable_estimate [MeasurableSpace T] (x : Fin n → Fin d → ℝ)
    (y : T → Fin n → ℝ) (hy : ∀ i, Measurable fun t => y t i) :
    Measurable (fun t => estimate x (y t)) := by
  have hc : Measurable (fun t => cross x (y t)) := by
    unfold cross
    fun_prop
  apply measurable_pi_lambda
  intro j
  simp only [estimate, mulVec, dotProduct]
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul ((measurable_pi_apply i).comp hc)

/-- Every input contributes a closed constraint in coefficient space. -/
theorem closed_errors (φ : X → Fin d → ℝ) (b : ℝ) :
    IsClosed {u : Fin d → ℝ | ∀ z, (u ⬝ᵥ φ z)^2 ≤ b} := by
  rw [Set.setOf_forall]
  refine isClosed_iInter fun z => isClosed_le ?_ continuous_const
  unfold dotProduct
  fun_prop

/-- One fresh batch gives a simultaneous guarantee for a fixed continuation. -/
theorem fresh_fit :
  ∀ {X S : Type*} [MeasurableSpace S] {d : ℕ} [NeZero d]
    (φ : X → Fin d → ℝ) (P : X → Measure S) [∀ z, IsProbabilityMeasure (P z)]
    (r : X → ℝ) (s : Finset X) (p : X → ℝ) (N : ℕ) (a : Fin (quota s p N) → X)
    (V : S → ℝ) (l : ℝ) (σ : ℝ≥0) (δ : ℝ),
    0 < N → validPlan φ s p → allocations s p N a →
    Measurable V → (∀ y, V y ∈ Set.Icc l (l+2*σ)) →
    (∃ θ, ∀ z, θ ⬝ᵥ φ z = backup P r V z) → 0 < δ → δ < 1 →
    1 - δ ≤ (rowLaw P a).real {ω | accurate φ P r a V ω
      ((d:ℝ) * (σ:ℝ)^2 * (Real.sqrt d + Real.sqrt (2 * Real.log (1/δ)))^2 / N)} := by
  intro X S _ d _ φ P _ r s p N a V l σ δ hN hp ha hm hb hlin hδ hd
  obtain ⟨θ,hθ⟩ := hlin
  obtain ⟨hi,hs⟩ := fresh_noise P a V l σ hm hb
  let ξ := fun i (ω : Fin (quota s p N) → S) => V (ω i) - ∫ y, V y ∂P (a i)
  apply (uniform_fit (rowLaw P a) φ s p N a θ ξ σ δ hN hp ha hi hs hδ hd).trans
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω z
  have he : (fun i => θ ⬝ᵥ (φ ∘ a) i + ξ i ω) =
      (fun i => r (a i) + V (ω i)) := by
    funext i
    rw [Function.comp_apply, hθ]
    unfold backup ξ
    ring
  specialize hω z
  rw [he,sub_dotProduct,hθ] at hω
  exact hω

variable [MeasurableSpace T]

/-- Joint measurability of the fitted coefficient in the parameter and the batch. -/
theorem measurable_update (φ : X → Fin d → ℝ) (r : X → ℝ) (a : Fin n → X)
    (V : T → S → ℝ) (hv : Measurable (Function.uncurry V)) :
    Measurable fun w : T × (Fin n → S) => regStep φ r a (V w.1) w.2 := by
  unfold regStep
  apply measurable_estimate
  intro i
  have h : Measurable (fun w : T × (Fin n → S) => (w.1,w.2 i)) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  exact measurable_const.add (hv.comp h)

/-- Pull the closed set back along the measurable error vector. The integral uses the Lean convention of zero for a nonintegrable section. -/
theorem measurable_accurate :
  ∀ {X S T : Type*} [MeasurableSpace S] [MeasurableSpace T] {d n : ℕ}
    (φ : X → Fin d → ℝ) (P : X → Measure S) [∀ z, IsProbabilityMeasure (P z)]
    (r : X → ℝ) (a : Fin n → X) (V : T → S → ℝ) (b : ℝ),
    0 < n → IsUnit (moment (φ ∘ a)) → Measurable (Function.uncurry V) →
    (∀ t, ∃ θ, ∀ z, θ ⬝ᵥ φ z = backup P r (V t) z) →
    MeasurableSet {w : T × (Fin n → S) | accurate φ P r a (V w.1) w.2 b} := by
  intro X S T _ _ d n φ P _ r a V b hn hg hv hc
  let c := fun t => estimate (φ ∘ a) (backup P r (V t) ∘ a)
  have hm : Measurable c := by
    apply measurable_estimate
    intro i
    exact measurable_const.add
      (hv.stronglyMeasurable.integral_prod_right (ν := P (a i))).measurable
  let e := fun w : T × (Fin n → S) => regStep φ r a (V w.1) w.2 - c w.1
  have he : Measurable e := (measurable_update φ r a V hv).sub (hm.comp measurable_fst)
  have eq : {w : T × (Fin n → S) | accurate φ P r a (V w.1) w.2 b} =
      e ⁻¹' {u | ∀ z, (u ⬝ᵥ φ z)^2 ≤ b} := by
    ext w
    have hmean : ∀ z, c w.1 ⬝ᵥ φ z = backup P r (V w.1) z :=
      recover_mean φ a _ hn hg (hc w.1)
    simp only [Set.mem_setOf_eq, Set.mem_preimage, accurate, e, sub_dotProduct, hmean]
  rw [eq]
  exact he (closed_errors φ b).measurableSet

end BanditRLProof.FixedRegression

import BanditRLProof.OnlineToBatch
import BanditRLProof.OnlineTrainingSample
import Mathlib.Probability.Independence.Basic

/-!
Francesco Orabona, arXiv 1912.13213v10, printed pp. 24–25, PDF pp. 36–37.
A finite sequence has a product law. Apply the weighted conversion and then the fixed-step pathwise regret estimate.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)

noncomputable section
namespace BanditRL.OnlineTraining

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [fd : FiniteDimensional ℝ E]

def trainingGap {N : ℕ} [NeZero N] (f : E → Fin N → ℝ) (α β : ℕ → ℝ) (η : ℝ)
    (p : SupportPolicy (E := E)) (T : ℕ) (u : E) : ℝ :=
  (∫ ω : Fin T → Fin N, empirical f ((range T).centerMass β
      (output fullSpace (fun _ => η) (tapeLoss f α ω) 0 p))
    ∂Measure.pi (fun _ : Fin T => (PMF.uniformOfFintype (Fin N)).toMeasure)) - empirical f u

theorem positive_rescale (g : E → ℝ) (a : ℝ) (ha : 0 < a)
    (hg : SubdifferentiableOn fullSpace (fun x => (g x : EReal))) :
    SubdifferentiableOn fullSpace (fun x => ((a * g x : ℝ) : EReal)) ∧
    ∀ x, SourceSubdifferential (fun v => ((a * g v : ℝ) : EReal)) x =
      (fun b : E => a • b) '' SourceSubdifferential (fun v => (g v : EReal)) x := by
  have pull : ∀ (x b : E), b ∈ SourceSubdifferential (fun v => (g v : EReal)) x ↔
      a • b ∈ SourceSubdifferential (fun v => ((a * g v : ℝ) : EReal)) x := by
    intro x b
    change (∀ y, (g x : EReal) + (inner ℝ b (y-x) : EReal) ≤ (g y : EReal)) ↔
      ∀ y, ((a * g x : ℝ) : EReal) + (inner ℝ (a • b) (y-x) : EReal) ≤ ((a * g y : ℝ) : EReal)
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff, real_inner_smul_left, ← mul_add,
      mul_le_mul_iff_right₀ ha]
  constructor
  · refine ⟨⟨fun _ => EReal.coe_ne_bot _, 0, a * g 0, rfl⟩, ?_⟩
    intro x hx
    have hb := BanditRL.OnlineSubgradientDescent.currentSubgradient_mem fullSpace _ hg x hx
    exact ⟨_,(pull x _).mp hb⟩
  · intro x
    ext b
    constructor
    · intro hb
      have eq : a • (a⁻¹ • b) = b := smul_inv_smul₀ ha.ne' b
      exact ⟨a⁻¹ • b, (pull x _).mpr (eq.symm ▸ hb), eq⟩
    · rintro ⟨v,hv,rfl⟩
      exact (pull x v).mp hv

theorem tape_conversion [MeasurableSpace E] [BorelSpace E]
    {N T : ℕ} [NeZero N] (hT : 0 < T) (f : E → Fin N → ℝ)
    (hf : Measurable (fun r : E × Fin N => f r.1 r.2))
    (hs : ∀ i, SubdifferentiableOn fullSpace (fun x => (f x i : EReal)))
    (α : ℕ → ℝ) (hα : ∀ t < T, 0 < α t) (η : ℝ) (p : SupportPolicy (E := E)) (u : E) :
    trainingGap f α α η p T u ≤
      (∫ ω : Fin T → Fin N, regret fullSpace (fun _ => η) (tapeLoss f α ω) 0 p u T
        ∂Measure.pi (fun _ : Fin T => (PMF.uniformOfFintype (Fin N)).toMeasure)) /
        (∑ t ∈ range T, α t) := by
  let ρ := (PMF.uniformOfFintype (Fin N)).toMeasure
  let P := Measure.pi (fun _ : Fin T => ρ)
  let Z := fun (t : ℕ) (ω : Fin T → Fin N) => if h : t < T then ω ⟨t,h⟩ else 0
  let X := fun (t : ℕ) (ω : Fin T → Fin N) =>
    output fullSpace (fun _ => η) (tapeLoss f α ω) 0 p t
  have draw : iIndepFun (fun j : Fin T => Z j.val) P := by
    have eq : (fun j : Fin T => Z j.val) = (fun j (ω : Fin T → Fin N) => ω j) := by
      funext j ω
      simp [Z, j.isLt]
    rw [eq]
    exact iIndepFun_pi (μ := fun _ : Fin T => ρ) (X := fun _ => id)
      (fun _ => aemeasurable_id)
  have law : ∀ t < T, P.map (Z t) = ρ := by
    intro t ht
    have eq : Z t = (fun ω : Fin T → Fin N => ω ⟨t,ht⟩) := by
      funext ω
      simp only [Z, dif_pos ht]
    rw [eq]
    exact (measurePreserving_eval (fun _ : Fin T => ρ) ⟨t,ht⟩).map_eq
  have past : ∀ t < T, ∃ A : Unit × (Fin t → Fin N) → E, Measurable A ∧
      ∀ ω, X t ω = A ((), fun j => Z j.val ω) := by
    intro t ht
    let extend := fun (v : Fin t → Fin N) (j : Fin T) =>
      if h : j.val < t then v ⟨j.val,h⟩ else 0
    refine ⟨fun r => X t (extend r.2), Measurable.of_discrete, ?_⟩
    intro ω
    apply tape_prefix f α η p t ht.le
    intro j hj
    simp only [extend, dif_pos hj, Z, dif_pos j.isLt]
  have key := (BanditRL.OnlineToBatch.theorem_3_1 (P := P) (ρ := ρ)
    fullSpace (fun x i => (f x i : EReal)) hs (by simpa only [EReal.toReal_coe] using hf)
    (fun _ _ => Integrable.of_finite) (fun _ => ()) Z X measurable_const
    (fun _ _ => Measurable.of_discrete) draw (indepFun_const_left _ _) past law α hT hα
    (Filter.Eventually.of_forall fun _ _ _ => Set.mem_univ _)
    (fun _ _ => Integrable.of_finite) Integrable.of_finite u (Set.mem_univ _)).2.2
  have mean (x : E) : (∫ i, f x i ∂ρ) = empirical f x := uniform_mean (f x)
  have ident (ω : Fin T → Fin N) :
      BanditRL.OnlineLearning.comparatorRegret (fun t x => α t * f x (Z t ω))
        (fun t => X t ω) u T =
      regret fullSpace (fun _ => η) (tapeLoss f α ω) 0 p u T := by
    rw [BanditRL.OnlineLearning.comparatorRegret_eq_sum]
    simp only [regret, tapeLoss, EReal.toReal_coe, X, Z]
  simp only [EReal.toReal_coe, mean, ident] at key
  exact sub_le_iff_le_add'.mpr key

theorem training_bound [MeasurableSpace E] [BorelSpace E]
    {N T : ℕ} [NeZero N] (hT : 0 < T) (f : E → Fin N → ℝ)
    (hf : Measurable (fun r : E × Fin N => f r.1 r.2))
    (hs : ∀ i, SubdifferentiableOn fullSpace (fun x => (f x i : EReal)))
    (R : ℝ) (hbound : ∀ i x b, b ∈ SourceSubdifferential (fun v => (f v i : EReal)) x → ‖b‖ ≤ R)
    (α : ℕ → ℝ) (hα : ∀ t < T, 0 < α t) (η : ℝ) (hη : 0 < η)
    (p : SupportPolicy (E := E))
    (hp : ∀ ω : Fin T → Fin N, LegalFeedback fullSpace (fun _ => η) (tapeLoss f α ω) 0 p T)
    (u : E) :
    trainingGap f α α η p T u ≤
      (‖u‖ ^ 2 / (2 * η) + η / 2 * (∑ t ∈ range T, (α t * R) ^ 2)) /
        (∑ t ∈ range T, α t) := by
  let P := Measure.pi (fun _ : Fin T => (PMF.uniformOfFintype (Fin N)).toMeasure)
  let r := fun ω : Fin T → Fin N => regret fullSpace (fun _ => η) (tapeLoss f α ω) 0 p u T
  let B := ‖u‖ ^ 2 / (2 * η) + η / 2 * (∑ t ∈ range T, (α t * R) ^ 2)
  have point : ∀ ω, r ω ≤ B := by
    intro ω
    let L := tapeLoss f α ω
    have legal : ∀ t < T, SubdifferentiableOn fullSpace (L t) := by
      intro t ht
      exact (positive_rescale (fun v => f v (if h : t < T then ω ⟨t,h⟩ else 0))
        (α t) (hα t ht) (hs _)).1
    have hstep := regret_fixed_coarse fullSpace η hη L 0 p (Set.mem_univ _) T
      legal (hp ω) u (Set.mem_univ _)
    refine hstep.trans ?_
    rw [zero_sub, norm_neg]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sum_le_sum fun t ht => ?_) (by positivity))
    have hv := mem_range.mp ht
    let i := if h : t < T then ω ⟨t,h⟩ else 0
    have hb : selected fullSpace (fun _ => η) L 0 p t ∈
        SourceSubdifferential (fun v => ((α t * f v i : ℝ) : EReal))
          (output fullSpace (fun _ => η) L 0 p t) := hp ω t hv
    rw [(positive_rescale (fun v => f v i) (α t) (hα t hv) (hs i)).2] at hb
    obtain ⟨b,hm,he⟩ := hb
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [← he, norm_smul, Real.norm_eq_abs, abs_of_pos (hα t hv)]
    exact mul_le_mul_of_nonneg_left (hbound i _ b hm) (hα t hv).le
  have e : (∫ ω, r ω ∂P) ≤ B := by
    simpa using (integral_mono (μ := P) (f := r) (g := fun _ => B)
      Integrable.of_finite (integrable_const _) point)
  exact (tape_conversion hT f hf hs α hα η p u).trans
    (div_le_div_of_nonneg_right e (sum_nonneg fun t ht => (hα t (mem_range.mp ht)).le))

end BanditRL.OnlineTraining

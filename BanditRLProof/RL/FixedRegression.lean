import Mathlib
import BanditRLProof.OFULGaussianEvaluatedMixture
/-!
Agarwal et al., June 27, 2026, Theorem A.10, printed p. 191.
Use the normalized moments in the theorem statement. A fixed-direction
sub-Gaussian estimate integrates against the same Gaussian prior as in
the shared OFUL library. Optimizing its scale gives both stated bounds.
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
namespace BanditRLProof.FixedRegression
variable {d n : ℕ}

/-- Empirical second moment divided by the actual row count. -/
noncomputable def moment (x : Fin n → Fin d → ℝ) :=
  (n : ℝ)⁻¹ • ∑ i, vecMulVec (x i) (x i)

/-- Average response times the corresponding feature. -/
noncomputable def cross (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ) :=
  (n : ℝ)⁻¹ • ∑ i, y i • x i

/-- The fixed-design ordinary least squares estimate. -/
noncomputable def estimate (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ) :=
  (moment x)⁻¹ *ᵥ cross x y

/-- Squared prediction error in the empirical second moment. -/
noncomputable def loss (x : Fin n → Fin d → ℝ) (θ : Fin d → ℝ) (y : Fin n → ℝ) : ℝ :=
  let e := estimate x y - θ
  e ⬝ᵥ (moment x *ᵥ e)

section
variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The normalized second moment pairs two sets of predictions. -/
theorem gram_pair (x : Fin n → Fin d → ℝ) (u v : Fin d → ℝ) :
    u ⬝ᵥ (moment x *ᵥ v) = (n:ℝ)⁻¹ * ∑ i, (u ⬝ᵥ x i) * (v ⬝ᵥ x i) := by
  unfold moment
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, sum_mulVec, dotProduct_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [vecMulVec_mulVec, dotProduct_smul, dotProduct_comm (x i) v]
  rfl

/-- An invertible empirical second moment is positive definite. -/
theorem gram_pd (x : Fin n → Fin d → ℝ) (hx : IsUnit (moment x)) :
    (moment x).PosDef := by
  have h : (moment x).PosSemidef := by
    apply posSemidef_iff_dotProduct_mulVec.mpr
    constructor
    · unfold Matrix.IsHermitian
      ext i j
      simp [moment, Matrix.sum_apply, vecMulVec, mul_comm]
    · intro v
      rw [star_trivial, gram_pair]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  exact h.posDef_iff_isUnit.mpr hx

/-- Only the averaged noise score remains after solving the normal equations. -/
theorem response_loss (x : Fin n → Fin d → ℝ) (hx : IsUnit (moment x))
    (θ : Fin d → ℝ) (r : Fin n → ℝ) :
    loss x θ (fun i => θ ⬝ᵥ x i + r i) =
      cross x r ⬝ᵥ ((moment x)⁻¹ *ᵥ cross x r) := by
  have e : cross x (fun i => θ ⬝ᵥ x i + r i) = moment x *ᵥ θ + cross x r := by
    unfold cross moment
    simp only [add_smul, Finset.sum_add_distrib, smul_add, smul_mulVec, sum_mulVec]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    ext j
    simp [vecMulVec_mulVec, dotProduct_comm θ, mul_comm]
  have h := (isUnit_iff_isUnit_det _).mp hx
  unfold loss estimate
  dsimp only
  rw [e, mulVec_add, mulVec_mulVec, nonsing_inv_mul _ h, one_mulVec,
    add_sub_cancel_left, mulVec_mulVec, mul_nonsing_inv _ h, one_mulVec, dotProduct_comm]
end

section
variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Average a family of fixed-direction bounds using the OFUL Gaussian integral. -/
theorem mix_bound (A G : Matrix (Fin d) (Fin d) ℝ) (ha : A.PosDef) (hg : G.PosSemidef)
    (r : Ω → Fin d → ℝ) (hr : AEMeasurable r μ)
    (he : ∀ z : Fin d → ℝ, (∫⁻ ω, ENNReal.ofReal
      (Real.exp (z ⬝ᵥ r ω - z ⬝ᵥ (G *ᵥ z) / 2)) ∂μ) ≤ 1) :
    (∫⁻ ω, ENNReal.ofReal (Real.sqrt (A.det / (A+G).det) *
      Real.exp (r ω ⬝ᵥ ((A+G)⁻¹ *ᵥ r ω) / 2)) ∂μ) ≤ 1 := by
  let ν := multivariateGaussian 0 A⁻¹
  let f (ω : Ω) (z : EuclideanSpace ℝ (Fin d)) := ENNReal.ofReal (Real.exp
    (⟪WithLp.toLp 2 (r ω), z⟫ - ⟪z, Matrix.toEuclideanCLM (𝕜 := ℝ) G z⟫ / 2))
  have hm : AEMeasurable (Function.uncurry f) (μ.prod ν) := by
    have h : AEMeasurable (fun p : Ω × EuclideanSpace ℝ (Fin d) =>
        WithLp.toLp 2 (r p.1)) (μ.prod ν) :=
      (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable hr.comp_fst
    have h2 : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) =>
        ⟪p.2, Matrix.toEuclideanCLM (𝕜 := ℝ) G p.2⟫ / 2) := by fun_prop
    exact (((h.inner (𝕜 := ℝ) measurable_snd.aemeasurable).sub h2.aemeasurable).exp).ennreal_ofReal
  have hs : ∀ ω, (∫⁻ z, f ω z ∂ν) = ENNReal.ofReal (Real.sqrt (A.det / (A+G).det) *
      Real.exp (r ω ⬝ᵥ ((A+G)⁻¹ *ᵥ r ω) / 2)) :=
    fun ω => OFUL.lintegral_gaussianQuadraticExponentialENNReal_multivariateGaussian_zero_inv
      A G ha hg (WithLp.toLp 2 (r ω))
  simp_rw [← hs]
  rw [lintegral_lintegral_swap hm]
  have h1 : (∫⁻ _z, (1:ℝ≥0∞) ∂ν) = 1 := by simp [ν]
  rw [← h1]
  refine lintegral_mono fun z => ?_
  simpa only [f, EuclideanSpace.inner_eq_star_dotProduct, Matrix.inner_toEuclideanCLM,
    star_trivial, WithLp.ofLp_toLp] using he z.ofLp
end

section
variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Independence controls the exponential for any fixed direction, including zero. -/
theorem direction (x : Fin n → Fin d → ℝ)
    (ξ : Fin n → Ω → ℝ) (σ : ℝ≥0) (hi : iIndepFun ξ μ)
    (hs : ∀ i, HasSubgaussianMGF (ξ i) (σ ^ 2) μ)
    (t : ℝ) (z : Fin d → ℝ) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp
      (z ⬝ᵥ (t • cross x (fun i => ξ i ω)) -
       z ⬝ᵥ (((t^2 * (σ:ℝ)^2 * (n:ℝ)⁻¹) • moment x) *ᵥ z) / 2)) ∂μ) ≤ 1 := by
  let b (i : Fin n) := t * (n:ℝ)⁻¹ * (z ⬝ᵥ x i)
  let f (i : Fin n) (ω : Ω) := b i * ξ i ω
  let c (i : Fin n) : ℝ≥0 := ⟨b i ^ 2, sq_nonneg _⟩ * σ ^ 2
  have hf : iIndepFun f μ := hi.comp (fun i y => b i * y)
    (fun i => measurable_const.mul measurable_id)
  have hmg := HasSubgaussianMGF.sum_of_iIndepFun hf (s := Finset.univ) (c := c)
    (fun i _ => (hs i).const_mul (b i))
  have e (ω : Ω) : z ⬝ᵥ (t • cross x (fun i => ξ i ω)) = ∑ i, f i ω := by
    unfold cross
    rw [dotProduct_smul, dotProduct_smul, dotProduct_sum, smul_eq_mul, smul_eq_mul,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_smul, smul_eq_mul]
    unfold f b
    ring
  have he : z ⬝ᵥ (((t^2 * (σ:ℝ)^2 * (n:ℝ)⁻¹) • moment x) *ᵥ z) = ((∑ i, c i : ℝ≥0) : ℝ) := by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, gram_pair, NNReal.coe_sum,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [c, NNReal.coe_mul, NNReal.coe_pow]
    change _ = (b i)^2 * (σ:ℝ)^2
    unfold b
    ring
  simp_rw [e, he, Real.exp_sub]
  have hint : Integrable (fun ω => Real.exp (∑ i, f i ω)) μ := by
    simpa using hmg.integrable_exp_mul 1
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.div_const _)
    (Filter.Eventually.of_forall fun ω => (div_pos (Real.exp_pos _) (Real.exp_pos _)).le),
    integral_div, ENNReal.ofReal_le_one]
  apply (div_le_one (Real.exp_pos _)).mpr
  simpa [mgf] using hmg.mgf_le 1
end

section
variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The determinant ratio collapses when the two matrices are proportional. -/
theorem tilt_value (A : Matrix (Fin d) (Fin d) ℝ) (ha : A.PosDef)
    (b : Fin d → ℝ) (t c : ℝ) (hc : 0 < c) :
    Real.sqrt (A.det / (A + c • A).det) *
      Real.exp ((t • b) ⬝ᵥ ((A + c • A)⁻¹ *ᵥ (t • b)) / 2) =
    Real.exp (t^2 * (b ⬝ᵥ (A⁻¹ *ᵥ b)) / (2*(1+c)) - d * Real.log (1+c) / 2) := by
  have hc1 : 0 < 1+c := by linarith
  letI := invertibleOfNonzero hc1.ne'
  have hu := isUnit_iff_ne_zero.mpr ha.det_pos.ne'
  have eq : A + c • A = (1+c) • A := by rw [add_smul, one_smul]
  rw [eq, det_smul, Fintype.card_fin, inv_smul _ _ hu, invOf_eq_inv,
    smul_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, dotProduct_smul]
  have hp : 0 < A.det / ((1+c)^d * A.det) := by have := ha.det_pos; positivity
  rw [← Real.exp_log (Real.sqrt_pos.mpr hp), ← Real.exp_add]
  congr 1
  rw [Real.log_sqrt hp.le, Real.log_div ha.det_pos.ne' (by have := ha.det_pos; positivity),
    Real.log_mul (by positivity) ha.det_pos.ne', Real.log_pow]
  simp only [smul_eq_mul]
  field_simp
  ring
end

section
variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The optimized exponential statistic has expectation at most one. -/
theorem mix_score (x : Fin n → Fin d → ℝ) (hx : IsUnit (moment x))
    (ξ : Fin n → Ω → ℝ) (σ : ℝ≥0) (hi : iIndepFun ξ μ)
    (hs : ∀ i, HasSubgaussianMGF (ξ i) (σ ^ 2) μ)
    (t c : ℝ) (hc : 0 < c) (ht : t^2 * (σ:ℝ)^2 * (n:ℝ)⁻¹ = c) :
    let b := fun ω => cross x (fun i => ξ i ω)
    let Z := fun ω => t^2 * (b ω ⬝ᵥ ((moment x)⁻¹ *ᵥ b ω)) / (2*(1+c)) -
      d * Real.log (1+c) / 2
    AEMeasurable Z μ ∧ (∫⁻ ω, ENNReal.ofReal (Real.exp (Z ω)) ∂μ) ≤ 1 := by
  intro b Z
  have hb : AEMeasurable b μ := by
    have hc' : Continuous (cross x) := by
      unfold cross
      fun_prop
    exact hc'.measurable.comp_aemeasurable
      (show AEMeasurable (fun ω i => ξ i ω) μ from aemeasurable_pi_iff.mpr fun i =>
        (hs i).aemeasurable)
  constructor
  · have hm : Continuous (fun v : Fin d → ℝ => t^2 * (v ⬝ᵥ ((moment x)⁻¹ *ᵥ v)) /
        (2*(1+c)) - d * Real.log (1+c) / 2) := by
      simp only [mulVec, dotProduct]
      fun_prop
    exact hm.measurable.comp_aemeasurable hb
  · have hp := gram_pd x hx
    have hh := direction x ξ σ hi hs t
    rw [ht] at hh
    have h := mix_bound (moment x) (c • moment x) hp (hp.posSemidef.smul hc.le)
      (fun ω => t • b ω) (hb.const_smul t) hh
    simp_rw [tilt_value _ hp _ _ _ hc] at h
    exact h
end

section
variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Choose a scale balancing the square roots of the dimension and the confidence cost. -/
theorem radius (D N σ u t c L : ℝ) (hD : 0 < D) (hN : 0 < N) (hs : 0 < σ) (hu : 0 < u)
    (hc : c = Real.sqrt (2*u) / Real.sqrt D) (ht : t^2 * σ^2 * N⁻¹ = c)
    (he : t^2 * L / (2*(1+c)) - D * Real.log (1+c) / 2 ≤ u) :
    Real.sqrt L ≤ σ * (Real.sqrt D + Real.sqrt (2*u)) / Real.sqrt N ∧
    L ≤ σ^2 * (D + 2 * Real.sqrt (2*D*u) + 2*u) / N := by
  have cp : 0 < c := by rw [hc]; positivity
  have hlog : Real.log (1+c) ≤ c := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1+c)]
  have ht2 : 0 < t^2 := by
    by_contra! h
    have hz := le_antisymm h (sq_nonneg t)
    rw [hz, zero_mul, zero_mul] at ht
    exact cp.ne ht
  have h1 : t^2 * L ≤ (u + D*c/2) * (2*(1+c)) := by
    apply (div_le_iff₀ (by positivity : 0 < 2*(1+c))).mp
    linarith [mul_le_mul_of_nonneg_left hlog hD.le]
  have h2 : (u + D*c/2) * (2*(1+c)) = c * (Real.sqrt D + Real.sqrt (2*u))^2 := by
    have hd := Real.sq_sqrt hD.le
    have hu2 := Real.sq_sqrt (show 0 ≤ 2*u by positivity)
    have hc1 : c * Real.sqrt D = Real.sqrt (2*u) :=
      (eq_div_iff (Real.sqrt_pos.mpr hD).ne').mp hc
    calc
      _ = ((Real.sqrt (2*u))^2/2 + Real.sqrt D ^ 2*c/2) * (2*(1+c)) := by rw [hd, hu2]; ring
      _ = _ := by rw [← hc1]; ring
  rw [h2, ← ht] at h1
  have h3 : L ≤ σ^2 * (Real.sqrt D + Real.sqrt (2*u))^2 / N := by
    apply le_of_mul_le_mul_left _ ht2
    convert h1 using 1
    ring
  constructor
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [div_pow, mul_pow, Real.sq_sqrt hN.le]
    exact h3
  · have h4 : Real.sqrt (2*D*u) = Real.sqrt D * Real.sqrt (2*u) := by
      rw [← Real.sqrt_mul hD.le]; congr 1; ring
    have heq : (Real.sqrt D + Real.sqrt (2*u))^2 = D + 2 * Real.sqrt (2*D*u) + 2*u := by
      rw [add_sq, Real.sq_sqrt hD.le, Real.sq_sqrt (show 0 ≤ 2*u by positivity), h4]
      ring
    rwa [← heq]
end

section
variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- An exponential moment bound yields one high-probability event. -/
theorem confidence (Z : Ω → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hm : AEMeasurable Z μ)
    (he : (∫⁻ ω, ENNReal.ofReal (Real.exp (Z ω)) ∂μ) ≤ 1) :
    1 - δ ≤ μ.real {ω | Z ω ≤ Real.log (1/δ)} := by
  let B := {ω | Z ω ≤ Real.log (1/δ)}
  have hdiv : 0 < 1/δ := by positivity
  have hm' : AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (Z ω))) μ :=
    hm.exp.ennreal_ofReal
  have hb : μ Bᶜ ≤ ENNReal.ofReal δ := by
    calc
      _ ≤ μ {ω | ENNReal.ofReal (1/δ) ≤ ENNReal.ofReal (Real.exp (Z ω))} := by
        apply measure_mono
        intro ω hω
        exact ENNReal.ofReal_le_ofReal ((Real.log_lt_iff_lt_exp hdiv).mp
          (lt_of_not_ge (show ¬ Z ω ≤ Real.log (1/δ) from hω))).le
      _ ≤ _ := (meas_ge_le_lintegral_div hm' (ENNReal.ofReal_pos.mpr hdiv).ne'
          ENNReal.ofReal_ne_top).trans <| by
        apply (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hdiv).ne' ENNReal.ofReal_ne_top).mpr
        rw [← ENNReal.ofReal_mul hδ.le, mul_one_div, div_self hδ.ne', ENNReal.ofReal_one]
        exact he
  have hbr : μ.real Bᶜ ≤ δ := by
    simpa [Measure.real, ENNReal.toReal_ofReal hδ.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  have h := measureReal_union_le (μ := μ) B Bᶜ
  rw [Set.union_compl_self, probReal_univ] at h
  change 1 - δ ≤ μ.real B
  linarith
end

section
variable {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Theorem A.10. Both bounds hold on the same event, including zero noise and dimension zero. -/
theorem fixed_design :
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d n : ℕ} [NeZero n] (x : Fin n → Fin d → ℝ) (θ : Fin d → ℝ)
    (ξ : Fin n → Ω → ℝ) (σ : ℝ≥0) (δ : ℝ),
    IsUnit (moment x) → iIndepFun ξ μ →
    (∀ i, HasSubgaussianMGF (ξ i) (σ ^ 2) μ) →
    0 < δ → δ < 1 →
    1 - δ ≤ μ.real {ω |
      let y := fun i => θ ⬝ᵥ x i + ξ i ω
      Real.sqrt (loss x θ y) ≤
        (σ:ℝ) * (Real.sqrt d + Real.sqrt (2 * Real.log (1/δ))) / Real.sqrt n ∧
      loss x θ y ≤ (σ:ℝ)^2 *
        ((d:ℝ) + 2 * Real.sqrt (2 * d * Real.log (1/δ)) + 2 * Real.log (1/δ)) / n} := by
  intro Ω _ μ _ d n _ x θ ξ σ δ hx hi hs hδ hd
  let y := fun ω i => θ ⬝ᵥ x i + ξ i ω
  let E := {ω | Real.sqrt (loss x θ (y ω)) ≤
        (σ:ℝ) * (Real.sqrt d + Real.sqrt (2 * Real.log (1/δ))) / Real.sqrt n ∧
      loss x θ (y ω) ≤ (σ:ℝ)^2 *
        ((d:ℝ) + 2 * Real.sqrt (2 * d * Real.log (1/δ)) + 2 * Real.log (1/δ)) / n}
  change 1 - δ ≤ μ.real E
  have hu : 0 < Real.log (1/δ) := Real.log_pos ((one_lt_div hδ).mpr hd)
  have hz (h : ∀ᵐ ω ∂μ, loss x θ (y ω) = 0) : 1 - δ ≤ μ.real E := by
    have he : E =ᵐ[μ] Set.univ := by
      filter_upwards [h] with ω hω
      apply propext
      change (Real.sqrt (loss x θ (y ω)) ≤ _ ∧ loss x θ (y ω) ≤ _) ↔ True
      rw [hω, Real.sqrt_zero]
      exact iff_true_intro ⟨by positivity, by positivity⟩
    rw [measureReal_congr he, probReal_univ]
    linarith
  by_cases h0 : d = 0
  · subst d
    exact hz (Filter.Eventually.of_forall fun ω => by simp [loss, dotProduct])
  by_cases hσ : σ = 0
  · subst σ
    have hn : ∀ᵐ ω ∂μ, ∀ i, ξ i ω = 0 := ae_all_iff.mpr fun i =>
      (show HasSubgaussianMGF (ξ i) 0 μ by simpa using hs i).ae_eq_zero_of_hasSubgaussianMGF_zero
    apply hz
    filter_upwards [hn] with ω hω
    unfold y
    rw [response_loss x hx θ (fun i => ξ i ω)]
    simp [cross, hω]
  have hs0 : 0 < (σ:ℝ) := by exact_mod_cast (pos_of_ne_zero hσ)
  have hn : 0 < (n:ℝ) := by exact_mod_cast (NeZero.pos n)
  have hdim : 0 < (d:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h0)
  let c := Real.sqrt (2 * Real.log (1/δ)) / Real.sqrt d
  have hc : 0 < c := by unfold c; positivity
  let t := Real.sqrt (c * n) / (σ:ℝ)
  have ht : t^2 * (σ:ℝ)^2 * (n:ℝ)⁻¹ = c := by
    unfold t
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
  obtain ⟨hm, he⟩ := mix_score x hx ξ σ hi hs t c hc ht
  apply (confidence _ δ hδ hm he).trans
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  unfold E y
  simp only [Set.mem_setOf_eq, response_loss x hx θ (fun i => ξ i ω)]
  exact radius _ _ _ _ _ _ _ hdim hn hs0 hu rfl ht hω
end

end BanditRLProof.FixedRegression

import BanditRLProof.RL.StoppedObservation

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 5, auxiliary analysis for Theorem 5.5, pp. 67–68.
Bound the normalized error uniformly, average it under one fixed law and compare an integrable risk envelope to the square-horizon target.
-/

open MeasureTheory Filter Topology
noncomputable section
namespace BanditRLProof.RL.FixedPrior

def errorCharge (k : ℕ) (x : ℝ) : ℝ :=
  (k:ℝ)*x * Real.exp (-((k:ℝ)*x/10000))

theorem risk_envelope (k : ℕ) (x N p R : ℝ) (hx : 0 ≤ x)
    (hn : x*N ≤ (k:ℝ)/10000+1) (hp : p * Real.exp ((k:ℝ)*x/10000) ≤ 1)
    (hr : R ≤ 2*x*N + 2*(k:ℝ)^2*x*p) :
    R ≤ 2*((k:ℝ)/10000+1) + 2*k*errorCharge k x := by
  have he := (le_div_iff₀ (Real.exp_pos ((k:ℝ)*x/10000))).2 hp
  rw [one_div,← Real.exp_neg] at he
  apply hr.trans
  unfold errorCharge
  linarith only [hn,mul_le_mul_of_nonneg_left he (mul_nonneg (sq_nonneg (k:ℝ)) hx)]

theorem charge_zero (k : ℕ) :
    errorCharge k 0 = 0 := by
  simp [errorCharge]

theorem charge_uniform (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ‖errorCharge k x‖ ≤ 10000 := by
  unfold errorCharge
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),Real.exp_neg,← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  linarith only [Real.add_one_le_exp ((k:ℝ)*x/10000)]

theorem charge_limit (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun k : ℕ => errorCharge k x) atTop (𝓝 0) := by
  rcases hx.eq_or_lt with h|h
  · subst x
    simpa only [charge_zero] using (tendsto_const_nhds (x := (0:ℝ)) (f := (atTop : Filter ℕ)))
  have ht : Tendsto (fun k : ℕ => (k:ℝ)*x/10000) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const h).atTop_div_const (by norm_num)
  have hc := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp ht).const_mul (10000:ℝ)
  rw [mul_zero] at hc
  refine hc.congr (fun k => ?_)
  simp only [Function.comp_apply,pow_one,errorCharge]
  ring

theorem fixed_prior_decay {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (x : Ω → ℝ) (hx : Measurable x) (hp : ∀ ω, 0 ≤ x ω) :
    Tendsto (fun k : ℕ => ∫ ω, errorCharge k (x ω) ∂μ) atTop (𝓝 0) := by
  have hm (k : ℕ) : Measurable (fun ω => errorCharge k (x ω)) := by
    unfold errorCharge
    fun_prop
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun k ω => errorCharge k (x ω)) (f := fun _ => (0:ℝ)) (fun _ => (10000:ℝ))
    (fun k => (hm k).aestronglyMeasurable) (integrable_const _)
    (fun k => Eventually.of_forall fun ω => charge_uniform k _ (hp ω))
    (Eventually.of_forall fun ω => charge_limit _ (hp ω))
  simpa only [integral_zero] using h

theorem below_square_target {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (x : Ω → ℝ) (hx : Measurable x) (hp : ∀ ω, 0 ≤ x ω)
    (R : ℕ → Ω → ℝ) (hi : ∀ k, Integrable (R k) μ)
    (hr : ∀ k : ℕ, 16 ≤ k → ∀ᵐ ω ∂μ,
      R k ω ≤ 2*((k:ℝ)/10000+1) + 2*k*errorCharge k (x ω)) :
    ∀ᶠ k : ℕ in atTop, 16 ≤ k ∧ (∫ ω, R k ω ∂μ) < Real.sqrt ((k:ℝ)^2)/2500 := by
  have he := (fixed_prior_decay μ x hx hp).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/20000 by norm_num))
  filter_upwards [he,eventually_ge_atTop 40000] with k h hk
  have hk' : 16 ≤ k := by omega
  refine ⟨hk',?_⟩
  have hc : (40000:ℝ) ≤ k := by exact_mod_cast hk
  have hm : Measurable (fun ω => errorCharge k (x ω)) := by
    unfold errorCharge
    fun_prop
  have hi' : Integrable (fun ω => errorCharge k (x ω)) μ :=
    (integrable_const (10000:ℝ)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun ω => charge_uniform k _ (hp ω))
  have hsum := integral_mono_ae (hi k)
    ((integrable_const (2*((k:ℝ)/10000+1))).add (hi'.const_mul (2*(k:ℝ)))) (hr k hk')
  simp only [Pi.add_apply] at hsum
  rw [integral_add (integrable_const _) (hi'.const_mul _),integral_const,probReal_univ,
    one_smul,integral_const_mul] at hsum
  rw [Real.sqrt_sq (by positivity)]
  change (∫ ω, errorCharge k (x ω) ∂μ) < 1/20000 at h
  linarith only [hc,hsum,mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

end BanditRLProof.RL.FixedPrior

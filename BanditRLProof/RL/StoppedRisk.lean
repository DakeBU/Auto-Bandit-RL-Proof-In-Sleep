import BanditRLProof.RL.StoppedResidual

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 5, auxiliary analysis for Theorem 5.5, pp. 67–68.
Take expectations, telescope the states, control the last overshoot and recover the envelope at square horizons.
-/

open MeasureTheory Filter Topology
noncomputable section
namespace BanditRLProof.RL.FixedPrior

theorem exponential_update {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W V D : Ω → ℝ) (x : ℝ) (hw : Integrable W μ) (hv : Integrable V μ)
    (hd : Integrable (fun ω => W ω * D ω) μ) (hz : (∫ ω, W ω * D ω ∂μ) = 0)
    (he : ∀ᵐ ω ∂μ, V ω ≤ W ω - x*(W ω*D ω)) :
    (∫ ω, V ω ∂μ) ≤ ∫ ω, W ω ∂μ := by
  have h := integral_mono_ae hv (hw.sub (hd.const_mul x)) he
  simp only [Pi.sub_apply] at h
  rw [integral_sub hw (hd.const_mul x),integral_const_mul,hz,mul_zero,sub_zero] at h
  exact h

theorem loss_update {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (S U C W D : Ω → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hs : Integrable S μ) (hu : Integrable U μ) (hc : Integrable C μ)
    (hw : Integrable W μ) (hd : Integrable D μ)
    (hz : (∫ ω, D ω ∂μ) = 0) (hm : (∫ ω, W ω ∂μ) ≤ 1)
    (he : ∀ᵐ ω ∂μ, C ω ≤ 2*(U ω-S ω) - 2*D ω + a*W ω) :
    (∫ ω, C ω ∂μ) ≤ 2*((∫ ω, U ω ∂μ) - ∫ ω, S ω ∂μ) + a := by
  have h := integral_mono_ae hc
    ((((hu.sub hs).const_mul 2).sub (hd.const_mul 2)).add (hw.const_mul a)) he
  simp only [Pi.sub_apply,Pi.add_apply] at h
  rw [integral_add _ (hw.const_mul a),integral_sub _ (hd.const_mul 2),integral_const_mul,
    integral_sub hu hs,integral_const_mul,integral_const_mul,hz] at h
  · linarith only [h,mul_le_mul_of_nonneg_left hm ha]
  · exact (hu.sub hs).const_mul 2
  · exact ((hu.sub hs).const_mul 2).sub (hd.const_mul 2)

theorem stopped_risk {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (b x : ℝ) (hb : 0 ≤ b) (hx : 0 ≤ x) (hu : x ≤ 1)
    (S Z C : ℕ → Ω → ℝ)
    (h0 : ∀ᵐ ω ∂μ, S 0 ω = 0)
    (hz : ∀ i < n, ∀ᵐ ω ∂μ, |Z i ω| ≤ 1)
    (hs : ∀ i < n, ∀ᵐ ω ∂μ, S (i+1) ω = stoppedAdd b (S i ω) (Z i ω))
    (hc : ∀ i < n, ∀ᵐ ω ∂μ, C i ω ≤ lossCeiling b x (S i ω))
    (hsi : ∀ i ≤ n, Integrable (S i) μ)
    (iw : ∀ i ≤ n, Integrable (fun ω => Real.exp (-x*S i ω)) μ)
    (ic : ∀ i < n, Integrable (C i) μ)
    (hdi : ∀ i < n, Integrable (fun ω => testResidual b x (S i ω) (Z i ω)) μ)
    (ip : ∀ i < n, Integrable (fun ω =>
      Real.exp (-x*S i ω)*testResidual b x (S i ω) (Z i ω)) μ)
    (hd : ∀ i < n, (∫ ω, testResidual b x (S i ω) (Z i ω) ∂μ) = 0)
    (hp : ∀ i < n, (∫ ω, Real.exp (-x*S i ω)*testResidual b x (S i ω) (Z i ω) ∂μ) = 0) :
    (∑ i ∈ Finset.range n, ∫ ω, C i ω ∂μ) ≤ 2*(b+1)+n*(2*x*Real.exp (-x*b)) := by
  let W := fun (i : ℕ) (ω : Ω) => Real.exp (-x*S i ω)
  let D := fun (i : ℕ) (ω : Ω) => testResidual b x (S i ω) (Z i ω)
  have hW (i : ℕ) (hi : i ≤ n) : (∫ ω, W i ω ∂μ) ≤ 1 := by
    induction i with
    | zero =>
      have e : (∫ ω, W 0 ω ∂μ) = ∫ _ω, (1:ℝ) ∂μ := by
        apply integral_congr_ae
        filter_upwards [h0] with ω hw
        simp [W,hw]
      simp [e]
    | succ i ih =>
      have ht : i < n := hi
      refine (exponential_update μ (W i) (W (i+1)) (D i) x (iw i ht.le)
        (iw (i+1) hi) (ip i ht) (hp i ht) ?_).trans (ih ht.le)
      filter_upwards [hs i ht,hz i ht] with ω he hg
      dsimp [W,D]
      rw [he]
      exact residual_exponential b _ _ x hx hu hg
  have hS (i : ℕ) (hi : i ≤ n) : ∀ᵐ ω ∂μ, |S i ω| ≤ b+1 := by
    induction i with
    | zero =>
      filter_upwards [h0] with ω hw
      rw [hw,abs_zero]
      linarith
    | succ i ih =>
      have ht : i < n := hi
      filter_upwards [ih ht.le,hs i ht,hz i ht] with ω hl he hg
      rw [he]
      exact barrier_overshoot _ _ _ hl hg
  have hr (i : ℕ) (hi : i ∈ Finset.range n) :
      (∫ ω, C i ω ∂μ) ≤ 2*((∫ ω, S (i+1) ω ∂μ) - ∫ ω, S i ω ∂μ) + 2*x*Real.exp (-x*b) := by
    have ht := Finset.mem_range.mp hi
    refine loss_update μ (S i) (S (i+1)) (C i) (W i) (D i) _ (by positivity)
      (hsi i ht.le) (hsi (i+1) ht) (ic i ht) (iw i ht.le) (hdi i ht) (hd i ht)
      (hW i ht.le) ?_
    filter_upwards [hs i ht,hc i ht] with ω hu' hc'
    rw [hu']
    exact loss_balance _ _ _ _ _ hx hc'
  have hfirst : (∫ ω, S 0 ω ∂μ) = 0 :=
    (integral_congr_ae (g := fun _ => (0:ℝ)) h0).trans (by simp)
  have hlast : (∫ ω, S n ω ∂μ) ≤ b+1 := by
    have he : ∀ᵐ ω ∂μ, S n ω ≤ b+1 := (hS n le_rfl).mono fun ω h => (le_abs_self _).trans h
    simpa using integral_mono_ae (hsi n le_rfl) (integrable_const (b+1)) he
  have total := Finset.sum_le_sum hr
  rw [Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_range_sub (fun j => ∫ ω, S j ω ∂μ),Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,hfirst,sub_zero] at total
  exact total.trans (by gcongr)

theorem square_conversion (k : ℕ) (x R : ℝ)
    (h : R ≤ 2*((k:ℝ)/10000+1)+(↑(k^2):ℝ)*(2*x*Real.exp (-x*((k:ℝ)/10000)))) :
    R ≤ 2*((k:ℝ)/10000+1)+2*k*errorCharge k x := by
  apply h.trans
  unfold errorCharge
  push_cast
  apply le_of_eq
  ring_nf

end BanditRLProof.RL.FixedPrior

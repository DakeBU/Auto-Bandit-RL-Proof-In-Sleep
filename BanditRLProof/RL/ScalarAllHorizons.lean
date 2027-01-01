import BanditRLProof.RL.ScalarScaledEnvelope

/-!
Fixed scalar prior in the model of Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Choose a large-horizon threshold before the compatible experiment.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ProbabilityTheory
noncomputable section
namespace BanditRLProof.RL.FixedPrior

theorem all_horizon_envelope (π : Measure ℝ) [IsProbabilityMeasure π] (a δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧
      (∫ m, (rootIndex n : ℝ)*scaledEnvelope a δ (rootIndex n) m ∂π) < δ * Real.sqrt n := by
  have h := (scaled_average π a δ hδ).comp root_diverges
  filter_upwards [eventually_gt_atTop (0:ℕ),
    h.eventually (Iio_mem_nhds (show δ/2 < δ by linarith))] with n hn hx
  obtain ⟨hp,hle,_⟩ := root_span n hn
  change (∫ m, scaledEnvelope a δ (rootIndex n) m ∂π) < δ at hx
  refine ⟨hn,?_⟩
  rw [integral_const_mul]
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left hx (Nat.cast_pos.mpr hp))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hle hδ.le

theorem all_horizon_risk {Ω : Type*} [MeasurableSpace Ω] (K : Kernel ℝ Ω)
    [IsMarkovKernel K] (D : Set ℝ) (m a l h δ : ℝ)
    (ha : a ∈ D) (hl : l ∈ D) (hh : h ∈ D)
    (he : ∀ y ∈ D, |y| ≤ |a| ∧ l ≤ y ∧ y ≤ h)
    (valid : ∀ z ∈ D, |m*z| ≤ 1) (hδ : 0 < δ) (n : ℕ) (hn : 0 < n)
    (r : ℕ → Ω → ℝ) (hr : ∀ i, Measurable (r i))
    (law : compatibleLaw K a l h (δ/4 * (rootIndex n : ℝ)) r n m) :
    scalarRisk K a l h (δ/4 * (rootIndex n : ℝ)) r n m ≤
      (rootIndex n : ℝ)*scaledEnvelope a δ (rootIndex n) m := by
  obtain ⟨hy,_⟩ := best_end_optimal D l h m hl hh (fun z hz => (he z hz).2)
  obtain ⟨hy',hyl,hyh⟩ := he _ hy
  have hk := (root_span n hn).1
  have hb : 0 < δ/4*(rootIndex n:ℝ) := by positivity
  exact (history_cost (K m) m a l h (bestEnd l h m) _ n hyl hyh hy'
    (he l hl).1 (he h hh).1 hb (valid a ha) r hr
    (fun i hi => (law i hi).1) (fun i hi => (law i hi).2)).trans
    (rescaled_path a δ m hδ n hn)

theorem prior_all_horizons (D : Set ℝ) (hd : D.Nonempty) (hc : IsCompact D)
    (π : Measure ℝ) [IsProbabilityMeasure π]
    (valid : ∀ᵐ m ∂π, ∀ z ∈ D, |m*z| ≤ 1) :
    ∃ a ∈ D, ∃ l ∈ D, ∃ h ∈ D, (∀ y ∈ D, |y| ≤ |a| ∧ l ≤ y ∧ y ≤ h) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, 0 < n ∧
        ∀ (Ω : Type*) [MeasurableSpace Ω] (K : Kernel ℝ Ω) [IsMarkovKernel K]
          (r : ℕ → Ω → ℝ), (∀ i, Measurable (r i)) →
          (∀ᵐ m ∂π, compatibleLaw K a l h (δ/4 * (rootIndex n : ℝ)) r n m) →
          (∫ m, scalarRisk K a l h (δ/4 * (rootIndex n : ℝ)) r n m ∂π) < δ * Real.sqrt n := by
  obtain ⟨a,ha,l,hl,h,hh,he⟩ := compact_actions D hd hc
  refine ⟨a,ha,l,hl,h,hh,he,?_⟩
  intro δ hδ
  filter_upwards [all_horizon_envelope π a δ hδ] with n hn
  refine ⟨hn.1,?_⟩
  intro Ω _ K _ r hr law
  apply lt_of_le_of_lt _ hn.2
  apply integral_mono_ae (scalar_risk_integrable K D _ _ _ _ ha hl hh π valid r hr n)
    ((scaled_integrable π a δ hδ (rootIndex n)).const_mul (rootIndex n:ℝ))
  filter_upwards [valid,law] with m hv hm
  exact all_horizon_risk K D m a l h δ ha hl hh he hv hδ n hn.1 r hr hm

end BanditRLProof.RL.FixedPrior

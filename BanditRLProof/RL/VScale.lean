import BanditRLProof.RL.VFailure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Agarwal et al., June 27, 2026. Lemma A.20, pp. 198–199. A fixed choice using the tied score can violate every
uniform multiple of the V rate on a family of finite instances.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

noncomputable section

namespace BanditRLProof.RL.UniformLoss

/-- The proposed V rate for one feature map, one coordinate, two actions, H two, unit weight budget and failure budget one half. -/
def unionVScale (m : ℕ) : ℝ :=
  4 * Real.sqrt ((Real.log (1 + 2 * (m:ℝ)) + Real.log (Real.exp 1 * m * 2) +
    Real.log 2) / m)

theorem union_scale_limit : Tendsto unionVScale atTop (nhds 0) := by
  have hn : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun m : ℕ => Real.log m / (m:ℝ)) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hn
  let c := Real.log 3 + 1 + 2 * Real.log 2
  have hc : Tendsto (fun m : ℕ => c / (m:ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hn
  have hu : Tendsto (fun m : ℕ => 4 * Real.sqrt (c/m + (Real.log m / m + Real.log m / m)))
      atTop (nhds 0) := by
    simpa using (hc.add (hl.add hl)).sqrt.const_mul (4:ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0:ℝ))) hu
  · exact Filter.Eventually.of_forall (fun m => by unfold unionVScale; positivity)
  · filter_upwards [eventually_ge_atTop 1] with m hm
    have h : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hp : (0:ℝ) < m := by linarith
    unfold unionVScale
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.sqrt_le_sqrt
    rw [← add_div,← add_div]
    apply div_le_div_of_nonneg_right _ hp.le
    have h1 := Real.log_le_log (by positivity : (0:ℝ) < 1 + 2 * m)
      (by linarith : (1:ℝ) + 2 * m ≤ 3 * m)
    rw [Real.log_mul (by norm_num) hp.ne'] at h1
    rw [Real.log_mul (by positivity) (by norm_num),Real.log_mul (by positivity) hp.ne',
      Real.log_exp]
    unfold c
    linarith

theorem scale_v :
  ∀ K : ℝ, 0 < K → ∀ᶠ m : ℕ in atTop,
    ∀ (n : ℕ) [NeZero n], n = 4*m^2 →
      let φ := tieFeature n
      let r := fun (_ : Fin n) (_ : Bool) => (1:ℝ)
      let C := weights φ 1 2
      let ν := repeatedLaw n
      IsProbabilityMeasure ν ∧ (∀ s a, ‖φ s a‖ ≤ 1) ∧
      (∀ s a, r s a ∈ Icc 0 1) ∧ K * unionVScale m < 1 ∧
      ∃ τ : ℝ → Bool, Measurable τ ∧
        (∀ (u : EuclideanSpace ℝ (Fin 1)) s a,
          u.ofLp ⬝ᵥ (φ s a).ofLp ≤ u.ofLp ⬝ᵥ (φ s (tiePolicy n τ u s)).ofLp) ∧
        Measure.pi (fun _ : Fin m => ν)
          {D | ∀ u ∈ C, ∀ v ∈ C, deviation ν (vLoss φ r (tiePolicy n τ) u v) D ≤ K * unionVScale m}
          ≤ (1:ℝ≥0∞)/4 := by
  intro K _
  have ht : Tendsto (fun m => K * unionVScale m) atTop (nhds 0) := by
    simpa using union_scale_limit.const_mul K
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    eventually_gt_atTop 0] with m hr hm
  intro n hn he φ r C ν
  obtain ⟨hp,hx,hy,hs⟩ := tie_threshold m n hm he _ hr
  exact ⟨hp,hx,hy,hr,hs⟩

end BanditRLProof.RL.UniformLoss

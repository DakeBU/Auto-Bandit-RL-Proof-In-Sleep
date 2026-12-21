import BanditRLProof.RL.TieOverfit

/-!
Agarwal et al., June 27, 2026. Lemma A.19(2), pp. 96 and 197–198, when a fixed tie rule may read the common
score. Fixed action priority and unique maximizers are outside this example.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open BanditRLProof.DiscountedRL

noncomputable section

namespace BanditRLProof.RL.UniformLoss

/-- The proposed V radius with two actions, horizon two, dimension and radius one and failure probability one half. -/
def vRadius (m : ℕ) : ℝ :=
  12 * Real.sqrt ((2 * Real.log (1 + 8 * (m:ℝ)) +
    Real.log (Real.exp 1 * m * 2) + Real.log 2) / m)

theorem v_small (m : ℕ) (hm : m = 2^14) : vRadius m < 1 := by
  have hlog : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h1 : Real.log (1 + 8 * (m:ℝ)) ≤ 18 := by
    have he : 1 + 8 * (m:ℝ) ≤ 2^18 := by norm_num [hm]
    have hl := Real.log_le_log (by positivity) he
    rw [Real.log_pow] at hl
    push_cast at hl
    linarith
  have h2 : Real.log (Real.exp 1 * m * 2) ≤ 16 := by
    rw [show Real.exp 1 * m * 2 = Real.exp 1 * 2^15 by rw [hm]; push_cast; ring,
      Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_pow]
    push_cast
    linarith
  unfold vRadius
  rw [mul_comm,← lt_div_iff₀ (by norm_num : (0:ℝ) < 12), Real.sqrt_lt' (by norm_num)]
  rw [div_lt_iff₀ (by norm_num [hm] : 0 < (m:ℝ))]
  have hm' : (m:ℝ) = 16384 := by norm_num [hm]
  linarith

theorem tie_threshold (m n : ℕ) [NeZero n] (hm : 0 < m) (he : n = 4*m^2)
    (b : ℝ) (hr : b < 1) :
    let φ := tieFeature n
    let r := fun (_ : Fin n) (_ : Bool) => (1:ℝ)
    let C := weights φ 1 2
    let ν := repeatedLaw n
    IsProbabilityMeasure ν ∧ (∀ s a, ‖φ s a‖ ≤ 1) ∧
    (∀ s a, r s a ∈ Icc 0 1) ∧
    ∃ τ : ℝ → Bool, Measurable τ ∧
      (∀ (u : EuclideanSpace ℝ (Fin 1)) s a,
        u.ofLp ⬝ᵥ (φ s a).ofLp ≤ u.ofLp ⬝ᵥ (φ s (tiePolicy n τ u s)).ofLp) ∧
      Measure.pi (fun _ : Fin m => ν)
        {D | ∀ u ∈ C, ∀ v ∈ C, deviation ν (vLoss φ r (tiePolicy n τ) u v) D ≤ b}
        ≤ (1:ℝ≥0∞)/4 := by
  intro φ r C ν
  let T := fun z : Fin n × Bool => (z.1,z.2,z.1)
  letI : IsProbabilityMeasure (uniformPairs n) := by unfold uniformPairs; infer_instance
  haveI hp : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map
    (μ := uniformPairs n) (measurable_of_finite T).aemeasurable
  obtain ⟨hx,hy,τ,hτ,greedy,fit⟩ := score_fit n m hm
  refine ⟨hp,hx,hy,τ,hτ,greedy,?_⟩
  let P := Measure.pi (fun _ : Fin m => uniformPairs n)
  let R := fun (D : Fin m → Fin n × Bool) (i : Fin m) => T (D i)
  have hR : P.map R = Measure.pi (fun _ : Fin m => ν) := by
    haveI : IsProbabilityMeasure ((uniformPairs n).map T) := hp
    exact Measure.pi_map_pi (μ := fun _ : Fin m => uniformPairs n)
      (f := fun _ => T) (fun _ => (measurable_of_finite T).aemeasurable)
  rw [← hR,Measure.map_apply (measurable_of_finite R) (Set.toFinite _).measurableSet]
  refine le_trans (b := P {D | ¬ Function.Injective (fun i => (D i).1)}) ?_
    ((state_collision n m).trans ?_)
  · apply measure_mono
    intro D hD hinj
    obtain ⟨u,hu,_,_,hd⟩ := fit D hinj
    have hg : deviation ν (vLoss φ r (tiePolicy n τ) u u) (R D) ≤ b :=
      hD u hu u hu
    exact (not_le.mpr hr) (hd.symm.trans_le hg)
  · rw [he]
    push_cast
    have ht : (m:ℝ≥0∞)^2 ≠ 0 := by positivity
    rw [ENNReal.div_eq_inv_mul,ENNReal.mul_inv (.inl (by norm_num)) (.inr ht), mul_assoc,
      ENNReal.inv_mul_cancel ht (by finiteness)]
    simp

theorem v_failure :
  ∀ (m n : ℕ) [NeZero n], m = 2^14 → n = 4*m^2 →
    let φ := tieFeature n
    let r := fun (_ : Fin n) (_ : Bool) => (1:ℝ)
    let C := weights φ 1 2
    let ν := repeatedLaw n
    IsProbabilityMeasure ν ∧ (∀ s a, ‖φ s a‖ ≤ 1) ∧
    (∀ s a, r s a ∈ Icc 0 1) ∧ vRadius m < 1 ∧
    ∃ τ : ℝ → Bool, Measurable τ ∧
      (∀ (u : EuclideanSpace ℝ (Fin 1)) s a,
        u.ofLp ⬝ᵥ (φ s a).ofLp ≤ u.ofLp ⬝ᵥ (φ s (tiePolicy n τ u s)).ofLp) ∧
      Measure.pi (fun _ : Fin m => ν)
        {D | ∀ u ∈ C, ∀ v ∈ C, deviation ν (vLoss φ r (tiePolicy n τ) u v) D ≤ vRadius m}
        ≤ (1:ℝ≥0∞)/4 := by
  intro m n hn hm he φ r C ν
  have hr := v_small m hm
  obtain ⟨hp,hx,hy,hs⟩ := tie_threshold m n (by rw [hm]; positivity) he _ hr
  exact ⟨hp,hx,hy,hr,hs⟩

end BanditRLProof.RL.UniformLoss

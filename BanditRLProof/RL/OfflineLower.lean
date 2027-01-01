import BanditRLProof.RL.LayeredValues
import BanditRLProof.RL.SignTesting
/-!
Agarwal et al., June 27, 2026, Theorem 3.13, printed pp. 46-50, with explicit qualifications.
For any fixed target policy, one endpoint of the layered family defeats
the estimator below half the separation. A single member of this family
cannot defeat every policy input to an estimator that reads the policy.
-/

open Matrix MeasureTheory ProbabilityTheory BanditRLProof.StageControl
namespace BanditRLProof.FixedRegression
section
variable {m H n : ℕ}

/-- A full array of ordinary input indices and actions, with n rows per decision date. -/
abbrev Inputs (m H n : ℕ) := Fin H → Fin n → Bool × Fin m
/-- At each date and row the record contains an input pair, an observed reward and a successor. -/
abbrev LogData (m H n : ℕ) := Fin H → Fin n → (Layer m × Bool) × ℝ × Layer m

/-- The two possible last-layer observations are plus and minus one. -/
def rewardSign (b : Bool) : ℝ := if b then 1 else -1

/-- Only the last date reads the independent signs. Successors depend on the recorded pairs. -/
def layerLog (u : Inputs m H n) (ω : Fin n → Bool) : LogData m H n :=
  fun h i =>
    let z := observedInput (u h i)
    (z,if h.val+1 = H then rewardSign (ω i) else 0,layerStep z)

/-- Interval success under the product law of the uniform input array and independent signs. -/
noncomputable def loggedSuccess (t v r : ℝ) (A : LogData m H n → Measure ℝ) : ℝ :=
  ∑ ω : Fin n → Bool, tapeMass t ω *
    ((Fintype.card (Inputs m H n) : ℝ)⁻¹ *
      ∑ u : Inputs m H n, (A (layerLog u ω)).real (Set.Icc (v-r) (v+r)))

end

section
variable {m H n : ℕ}

/-- Every array has the same weight as the product of the uniform row probabilities. -/
theorem input_product (m H n : ℕ) :
    (Fintype.card (Inputs m H n) : ℝ)⁻¹ =
      ∏ _h : Fin H, ∏ _i : Fin n, (2*(m:ℝ))⁻¹ := by
  simp [Inputs,Fintype.card_prod]
  rw [← inv_pow, ← inv_pow, _root_.mul_inv_rev]

/-- The mean of the observed final reward agrees with the ordinary-state reward of the mean model. -/
theorem reward_mean (t : ℝ) :
    ∑ b, signMass t b * rewardSign b = t := by
  rw [Fintype.sum_bool]
  simp [signMass,rewardSign]
  ring

/-- Uniformly average a finite family of conditional output distributions. -/
theorem mix_output {U : Type*} [Fintype U] [Nonempty U] (f : U → Measure ℝ)
    (hf : ∀ u, IsProbabilityMeasure (f u)) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ E, μ.real E = (Fintype.card U : ℝ)⁻¹ * ∑ u, (f u).real E := by
  let μ := (Fintype.card U : ENNReal)⁻¹ • Measure.sum f
  have he (E : Set ℝ) : μ E = (Fintype.card U : ENNReal)⁻¹ * ∑ u, f u E := by
    unfold μ
    rw [Measure.smul_apply, Measure.sum_apply_of_countable,tsum_fintype]
    rfl
  refine ⟨μ,⟨?_⟩,fun E => ?_⟩
  · rw [he]
    simp only [measure_univ,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_pos.ne') (by finiteness)
  · simp only [Measure.real_def,he,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast]
    rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]

/-- One conditional output law represents every signal after averaging the ancillary inputs. -/
theorem common_output :
  ∀ {m H n : ℕ} (A : LogData m H n → Measure ℝ), 0 < m →
    (∀ x, IsProbabilityMeasure (A x)) →
    ∃ T : (Fin n → Bool) → Measure ℝ, (∀ ω, IsProbabilityMeasure (T ω)) ∧
      ∀ t v r, loggedSuccess t v r A = successAt t v r T := by
  intro m H n A hm hA
  letI : NeZero m := ⟨hm.ne'⟩
  choose T hT he using fun ω : Fin n → Bool =>
    mix_output (fun u : Inputs m H n => A (layerLog u ω)) (fun _ => hA _)
  refine ⟨T,hT,fun t v r => ?_⟩
  simp only [successAt,loggedSuccess,he]
end

section
variable {m H n : ℕ}

/-- Every sampled input and successor is determined by the input sequence alone. -/
theorem log_pair (u : Inputs m H n) (ω : Fin n → Bool) (h : Fin H) (i : Fin n) :
    (layerLog u ω h i).1 = observedInput (u h i) ∧
    (layerLog u ω h i).2.2 = layerStep (observedInput (u h i)) := ⟨rfl,rfl⟩

/-- The mean sampled reward at each ordinary pair agrees with its expected-reward model. -/
theorem log_mean (u : Inputs m H n) (h : Fin H) (i : Fin n) (t : ℝ) :
    ∑ b, signMass t b * (layerLog u (fun _ => b) h i).2.1 =
      layerMean H t h.val (observedInput (u h i)) := by
  by_cases hh : h.val+1 = H
  · have he : ¬ h.val+1 < H := by omega
    simp only [layerLog,layerMean,observedInput,if_pos hh,if_neg he]
    exact reward_mean t
  · have he : h.val+1 < H := by omega
    simp [layerLog,layerMean,observedInput,hh,he]

/-- The success functional stays in the probability interval for admissible signals. -/
theorem logged_bounds (t v r : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (A : LogData m H n → Measure ℝ) (hA : ∀ x, IsProbabilityMeasure (A x)) :
    loggedSuccess t v r A ∈ Set.Icc (0:ℝ) 1 := by
  have hp (ω : Fin n → Bool) : 0 ≤ tapeMass t ω := by
    apply Finset.prod_nonneg
    intro i _
    unfold signMass
    split <;> linarith [ht.1,ht.2]
  have hu (ω : Fin n → Bool) (u : Inputs m H n) :
      (A (layerLog u ω)).real (Set.Icc (v-r) (v+r)) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hi (ω : Fin n → Bool) :
      (Fintype.card (Inputs m H n) : ℝ)⁻¹ *
      ∑ u, (A (layerLog u ω)).real (Set.Icc (v-r) (v+r)) ≤ 1 := by
    apply le_trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun u _ => hu ω u)) (by positivity : 0 ≤ (Fintype.card (Inputs m H n) : ℝ)⁻¹))
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    exact inv_mul_le_one
  constructor
  · exact Finset.sum_nonneg fun ω _ => mul_nonneg (hp ω)
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => measureReal_nonneg))
  · apply le_trans _ (tape_total n t).le
    exact Finset.sum_le_sum fun ω _ => mul_le_of_le_one_right (hp ω) (hi ω)
end

section
variable {m H n : ℕ}

/-- A constant estimate succeeds with certainty when it equals the target. -/
theorem logged_constant (m H n : ℕ) (hm : 0 < m) (t v : ℝ) :
    loggedSuccess (m := m) (H := H) (n := n) t v 0 (fun _ => Measure.dirac v) = 1 := by
  letI : NeZero m := ⟨hm.ne'⟩
  have hp : (Fintype.card (Inputs m H n) : ℝ) ≠ 0 := by positivity
  have hv : v ∈ Set.Icc (v-0) (v+0) := by simp
  simp only [loggedSuccess,Measure.real_def,Measure.dirac_apply_of_mem hv,ENNReal.toReal_one,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,inv_mul_cancel₀ hp,tape_total]

/-- A randomized state rule can place any prescribed probability on the jump action. -/
theorem encode_rule (m H : ℕ) (v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    ∃ π : Rule (Layer m) Bool, stateOnly π ∧
      (π.law (H-1) ((fun _ => Sum.inl ()),Sum.inl ())).real {true} = v := by
  let μ : Measure Bool := ENNReal.ofReal v • Measure.dirac true +
    ENNReal.ofReal (1-v) • Measure.dirac false
  have hp : IsProbabilityMeasure μ := by
    constructor
    simp only [μ,Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_add hv.1 (sub_nonneg.mpr hv.2)]
    simp
  obtain ⟨π,hπ,he⟩ := state_lift (fun _ => Kernel.const (Layer m) μ) (fun _ => by infer_instance)
  refine ⟨π,hπ,?_⟩
  rw [he,Kernel.const_apply,Measure.real_def]
  simp [μ,Measure.add_apply,Measure.smul_apply,ENNReal.toReal_ofReal hv.1]

/-- No member of this particular family defeats every policy input of the same estimator. -/
theorem policy_order :
  ∀ (m H n : ℕ), 0 < m → 0 < H →
    ∃ A : Rule (Layer m) Bool → LogData m H n → Measure ℝ,
      (∀ π x, IsProbabilityMeasure (A π x)) ∧
      ∀ (t : ℝ) (M : Model (Layer m) Bool), t ∈ Set.Icc 0 ((Real.sqrt m)⁻¹ ^ H) →
        layerSpec H t M → ∃ π, stateOnly π ∧
          ∀ p, loggedSuccess t (runV (reverseData M H) π H p (Sum.inl ())) 0 (A π) = 1 := by
  intro m H n hm hh
  let read := fun π : Rule (Layer m) Bool =>
    (π.law (H-1) ((fun _ => Sum.inl ()),Sum.inl ())).real {true}
  refine ⟨fun π _ => Measure.dirac (read π),fun _ _ => inferInstance,?_⟩
  intro t M ht hs
  obtain ⟨π,hπ,he⟩ := encode_rule m H (amplitude m H t 0) (amplitude_bounds hm ht 0)
  refine ⟨π,hπ,fun p => ?_⟩
  have he' : read π = t * Real.sqrt m ^ H := by simpa [read,amplitude] using he
  rw [(layer_span m H t M hm hh ht hs).2 π p,← he']
  exact logged_constant m H n hm t _
end

section
/-- After fixing the target policy, at least one endpoint defeats the given estimator. -/
theorem fixed_lower :
  ∀ (m H n : ℕ) (r : ℝ) (π : Rule (Layer m) Bool)
    (A : LogData m H n → Measure ℝ),
    0 < m → 0 < H → 0 ≤ r → r < 1/2 → 2*n ≤ m^H →
    (∀ x, IsProbabilityMeasure (A x)) →
    ∃ (t : ℝ) (M : Model (Layer m) Bool), (t = 0 ∨ t = (Real.sqrt m)⁻¹ ^ H) ∧
      layerSpec H t M ∧ policySpan M H layerFeature ∧
      (∀ z : Layer m × Bool, layerFeature z ⬝ᵥ layerFeature z = 1) ∧
      ((2*(m:ℝ))⁻¹ • ∑ i : Bool × Fin m,
        vecMulVec (layerFeature (observedInput i)) (layerFeature (observedInput i))) =
        (2*(m:ℝ))⁻¹ • (1 : Matrix (Bool × Fin m) (Bool × Fin m) ℝ) ∧
      ∀ p, loggedSuccess t (runV (reverseData M H) π H p (Sum.inl ())) r A < 9/10 := by
  intro m H n r π A hm hh hr hr' hn hA
  obtain ⟨T,hT,he⟩ := common_output A hm hA
  have hc := layer_coverage m hm
  let δ := (Real.sqrt m)⁻¹ ^ H
  have hf : successAt 0 0 r T < 9/10 ∨ successAt δ 1 r T < 9/10 := by
    by_contra! h
    exact (not_lt.mpr hn) (sign_scale m H n r T hm hh hT hr hr' h.1 h.2)
  rcases hf with h | h
  · have ht : (0:ℝ) ∈ Set.Icc 0 δ := ⟨le_rfl,by unfold δ;positivity⟩
    obtain ⟨M,hs⟩ := layer_exists m H 0 hm hh ht
    obtain ⟨hsp,hv⟩ := layer_span m H 0 M hm hh ht hs
    refine ⟨0,M,Or.inl rfl,hs,hsp,hc.1,hc.2.2,fun p => ?_⟩
    rw [hv π p,zero_mul,he]
    exact h
  · have ht : δ ∈ Set.Icc 0 δ := ⟨by unfold δ;positivity,le_rfl⟩
    obtain ⟨M,hs⟩ := layer_exists m H δ hm hh ht
    obtain ⟨hsp,hv⟩ := layer_span m H δ M hm hh ht hs
    refine ⟨δ,M,Or.inr rfl,hs,hsp,hc.1,hc.2.2,fun p => ?_⟩
    have hu : δ * Real.sqrt m ^ H = 1 := by
      unfold δ
      rw [inv_pow,inv_mul_cancel₀ (by positivity)]
    rw [hv π p,hu,he]
    exact h
end

end BanditRLProof.FixedRegression

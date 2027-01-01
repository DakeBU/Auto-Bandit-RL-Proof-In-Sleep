import BanditRLProof.RL.EmpiricalDeviation
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Process.Filtration

/-!
Agarwal et al., June 27, 2026, Appendix A, Lemma A.9, p. 191. Counterexample with adapted features that can see the same-round noise.
This does not challenge a bound with predictable features or its use with pre-reward LinUCB actions.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL

noncomputable section

namespace BanditRLProof.RL.AdaptedDesign

/-- Two fair signs in sequence, followed by zeros. Index t denotes printed round t + 1. -/
def draw (t : ℕ) (w : Bool × Bool) : ℝ :=
  match t with
  | 0 => if w.1 then 1 else -1
  | 1 => if w.2 then 1 else -1
  | _ => 0

/-- Feature observing the current draw, as permitted by adaptation alone. -/
def direction (t : ℕ) (w : Bool × Bool) : ℝ := draw t w

/-- Scalar design with initial value two. -/
def energy (n : ℕ) (w : Bool × Bool) : ℝ :=
  2 + ∑ t ∈ Finset.range n, (direction t w)^2

/-- Scalar sum of products of a feature and its contemporaneous noise. -/
def paired (n : ℕ) (w : Bool × Bool) : ℝ :=
  ∑ t ∈ Finset.range n, direction t w * draw t w

/-- Squared confidence threshold at failure level 24/25, with initial design two and unit noise scale. -/
def ceilingAt (v : ℝ) : ℝ :=
  2 * Real.log (Real.sqrt v / Real.sqrt 2 / (24/25))

theorem fresh_second (f : Bool → ℝ) :
    (fairBit.prod fairBit)[fun w => f w.2 | MeasurableSpace.comap Prod.fst inferInstance]
      =ᵐ[fairBit.prod fairBit] fun _ => ∫ y, f y ∂fairBit := by
  have hi : Indep (MeasurableSpace.comap Prod.snd inferInstance)
      (MeasurableSpace.comap Prod.fst inferInstance) (fairBit.prod fairBit) :=
    (indepFun_prod (μ := fairBit) (ν := fairBit) measurable_id measurable_id).symm
  have hm : Measurable[MeasurableSpace.comap Prod.snd inferInstance]
      (fun w : Bool × Bool => f w.2) :=
    (measurable_of_finite f).comp (Measurable.of_comap_le le_rfl)
  have h := condExp_indep_eq measurable_snd.comap_le measurable_fst.comap_le hm.stronglyMeasurable hi
  simpa only [integral_fun_snd, probReal_univ, one_smul] using h

theorem sign_law (m : MeasurableSpace (Bool × Bool)) (y : Bool × Bool → Bool)
    (hf : ∀ f : Bool → ℝ, (fairBit.prod fairBit)[fun w => f (y w) | m]
      =ᵐ[fairBit.prod fairBit] fun _ => ∫ i, f i ∂fairBit) :
    let μ := fairBit.prod fairBit
    (μ[fun w => (if y w then (1:ℝ) else -1) | m] =ᵐ[μ] fun _ => 0) ∧
    ∀ u : ℝ, ∀ᵐ w ∂μ,
      μ[fun z => Real.exp (u * (if y z then 1 else -1)) | m] w ≤ Real.exp (u^2 / 2) := by
  intro μ
  let f : Bool → ℝ := fun i => if i then 1 else -1
  have hz : (∫ i, f i ∂fairBit) = 0 := by
    rw [integral_fintype (Integrable.of_finite)]
    simp [fair_mass,f]
  refine ⟨?_,?_⟩
  · have h := hf f
    rw [hz] at h
    exact h
  · intro u
    have hmem : ∀ᵐ i ∂fairBit, f i ∈ Set.Icc (-1:ℝ) 1 := by
      filter_upwards with i
      cases i <;> norm_num [f,Set.mem_Icc]
    have h := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (measurable_of_finite f).aemeasurable hmem hz).mgf_le u
    norm_num [mgf] at h
    filter_upwards [hf (fun i => Real.exp (u * f i))] with w hw
    exact hw.le.trans h

theorem timing :
  let μ := fairBit.prod fairBit
  IsProbabilityMeasure μ ∧
  ∃ F : Filtration ℕ (inferInstance : MeasurableSpace (Bool × Bool)),
    F 0 = ⊥ ∧ F 1 = MeasurableSpace.comap Prod.fst inferInstance ∧
    (∀ k : ℕ, F (k+2) = (inferInstance : MeasurableSpace (Bool × Bool))) ∧
    ¬ Measurable[F 0] (direction 0) ∧
    ∀ t : ℕ, Measurable[F (t+1)] (direction t) ∧ Measurable[F (t+1)] (draw t) ∧
      (μ[draw t | F t] =ᵐ[μ] fun _ => 0) ∧
      ∀ u : ℝ, ∀ᵐ w ∂μ,
        μ[fun z => Real.exp (u * draw t z) | F t] w ≤ Real.exp (u^2 / 2) := by
  intro μ
  have hfull : ∀ t, Measurable (draw t) := fun _ => measurable_of_finite _
  let M : MeasurableSpace (Bool × Bool) := inferInstance
  let M₁ : MeasurableSpace (Bool × Bool) := MeasurableSpace.comap Prod.fst inferInstance
  have h₁ : M₁ ≤ M := measurable_fst.comap_le
  let stage : ℕ → MeasurableSpace (Bool × Bool) := fun t =>
    match t with
    | 0 => ⊥
    | 1 => M₁
    | _ => M
  have mono : Monotone stage := by
    apply monotone_nat_of_le_succ
    rintro (_|_|t)
    · exact bot_le
    · exact h₁
    · exact le_rfl
  have below : ∀ t, stage t ≤ M := by
    rintro (_|_|t)
    · exact bot_le
    · exact h₁
    · exact le_rfl
  let F : Filtration ℕ M := ⟨stage,mono,below⟩
  refine ⟨by dsimp [μ]; infer_instance,F,rfl,rfl,fun _ => rfl,?_,?_⟩
  · intro h
    have hs : MeasurableSet[⊥] (direction 0 ⁻¹' {(1:ℝ)}) := h (measurableSet_singleton _)
    rcases MeasurableSpace.measurableSet_bot_iff.mp hs with he|he
    · have hin : (true,true) ∈ direction 0 ⁻¹' {(1:ℝ)} := by simp [direction,draw]
      simp [he] at hin
    · have hin : (false,true) ∈ direction 0 ⁻¹' {(1:ℝ)} := by rw [he]; exact Set.mem_univ _
      norm_num [direction,draw] at hin
  · rintro (_|_|t)
    · have hm : Measurable[M₁] (draw 0) :=
        (measurable_of_finite (fun i : Bool => if i then (1:ℝ) else -1)).comp
          (Measurable.of_comap_le (f := Prod.fst) le_rfl)
      refine ⟨hm,hm,sign_law ⊥ Prod.fst ?_⟩
      intro f
      rw [condExp_bot, integral_fun_fst, probReal_univ, one_smul]
    · have hm : Measurable[M] (draw 1) := hfull 1
      exact ⟨hm,hm,sign_law M₁ Prod.snd fresh_second⟩
    · have hm : Measurable[M] (draw (t+2)) := hfull (t+2)
      refine ⟨hm,hm,?_,?_⟩
      · change μ[fun _ => (0:ℝ) | M] =ᵐ[μ] fun _ => 0
        rw [condExp_const le_rfl]
      · intro u
        change ∀ᵐ w ∂μ, μ[fun _ => Real.exp (u * 0) | M] w ≤ _
        rw [condExp_const le_rfl]
        filter_upwards with w
        simpa using Real.one_le_exp_iff.mpr (show 0 ≤ u^2 / 2 by positivity)

theorem threshold : ceilingAt 4 < 1 := by
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  have h2 : Real.sqrt 2 < 36/25 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have he : (2:ℝ)/Real.sqrt 2 = Real.sqrt 2 := by
    apply (div_eq_iff (by positivity)).mpr
    rw [Real.mul_self_sqrt (by norm_num)]
  unfold ceilingAt
  rw [h4, he]
  linarith [Real.log_le_sub_one_of_pos (show 0 < Real.sqrt 2 / (24/25) by positivity)]

theorem excess :
  ∀ w, energy 2 w = 4 ∧ paired 2 w = 2 ∧
    ceilingAt (energy 2 w) < (paired 2 w)^2 / energy 2 w ∧
    Real.sqrt (ceilingAt (energy 2 w)) < Real.sqrt ((paired 2 w)^2 / energy 2 w) := by
  intro w
  have h : energy 2 w = 4 ∧ paired 2 w = 2 := by
    rcases w with ⟨a,b⟩
    cases a <;> cases b <;> norm_num [energy,paired,direction,draw,Finset.sum_range_succ]
  refine ⟨h.1,h.2,?_⟩
  rw [h.1,h.2,show (2:ℝ)^2 / 4 = 1 by norm_num,Real.sqrt_one]
  exact ⟨threshold, (Real.sqrt_lt' zero_lt_one).mpr (by simpa using threshold)⟩

theorem failure :
  let μ := fairBit.prod fairBit
  (0:ℝ) < 24/25 ∧ (24:ℝ)/25 < 1 ∧
  μ {w | ∀ n : ℕ, 0 < n → (paired n w)^2 / energy n w ≤ ceilingAt (energy n w)} = 0 ∧
  μ {w | ∀ n : ℕ, 0 < n → Real.sqrt ((paired n w)^2 / energy n w) ≤
    Real.sqrt (ceilingAt (energy n w))} = 0 := by
  intro μ
  refine ⟨by norm_num,by norm_num,?_,?_⟩
  · have he : {w | ∀ n : ℕ, 0 < n → (paired n w)^2 / energy n w ≤ ceilingAt (energy n w)} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      exact fun w hw => (not_le.mpr (excess w).2.2.1) (hw 2 (by decide))
    rw [he,measure_empty]
  · have he : {w | ∀ n : ℕ, 0 < n → Real.sqrt ((paired n w)^2 / energy n w) ≤
        Real.sqrt (ceilingAt (energy n w))} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      exact fun w hw => (not_le.mpr (excess w).2.2.2) (hw 2 (by decide))
    rw [he,measure_empty]

end BanditRLProof.RL.AdaptedDesign

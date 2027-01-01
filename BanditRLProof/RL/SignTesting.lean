import Mathlib
/-!
Agarwal et al., June 27, 2026, Theorem 3.13, two-point argument on p. 50.
The two success intervals intersect at radius one half. Below that
radius, compare the exact second moment on sign sequences with a
pointwise bound for every conditional law of the output.
-/

open MeasureTheory
namespace BanditRLProof.FixedRegression
section
variable {n : ℕ}

/-- Mass of one sign with the given mean. True encodes the positive reward. -/
noncomputable def signMass (δ : ℝ) (b : Bool) : ℝ :=
  if b then (1+δ)/2 else (1-δ)/2

/-- Mass of a sequence of independent signs. -/
noncomputable def tapeMass (δ : ℝ) (ω : Fin n → Bool) : ℝ :=
  ∏ i, signMass δ (ω i)

/-- Probability that a conditional output falls in the closed target interval. -/
noncomputable def successAt (δ v r : ℝ) (T : (Fin n → Bool) → Measure ℝ) : ℝ :=
  ∑ ω, tapeMass δ ω * (T ω).real (Set.Icc (v-r) (v+r))

end

section
variable {n : ℕ}

/-- Independent signs have total mass one. -/
theorem tape_total (n : ℕ) (δ : ℝ) :
    ∑ ω : Fin n → Bool, tapeMass δ ω = 1 := by
  unfold tapeMass
  rw [← Fintype.prod_sum (fun _ : Fin n => signMass δ)]
  have h : ∑ b, signMass δ b = 1 := by rw [Fintype.sum_bool];simp [signMass];ring
  simp only [h, Finset.prod_const_one]

/-- Every tape is possible under the unbiased sign law, including the empty tape. -/
theorem fair_positive (ω : Fin n → Bool) : 0 < tapeMass 0 ω := by
  apply Finset.prod_pos
  intro i _
  cases h : ω i <;> norm_num [signMass]

/-- Exact second moment relative to independent unbiased signs. -/
theorem tape_second (n : ℕ) (δ : ℝ) :
    ∑ ω : Fin n → Bool, tapeMass δ ω ^ 2 / tapeMass 0 ω = (1 + δ^2)^n := by
  let f := fun (_ : Fin n) (b : Bool) => signMass δ b ^ 2 / signMass 0 b
  have hs (i : Fin n) : ∑ b, f i b = 1 + δ^2 := by
    rw [Fintype.sum_bool]
    norm_num [f,signMass]
    ring
  calc
    _ = ∑ ω : Fin n → Bool, ∏ i, f i (ω i) := by
      apply Finset.sum_congr rfl
      intro ω _
      unfold tapeMass f
      rw [Finset.prod_div_distrib, Finset.prod_pow]
    _ = _ := by rw [← Fintype.prod_sum f]; simp only [hs,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- A small squared signal budget keeps the second moment below two or equal to two. -/
theorem tape_small (δ : ℝ) (h : δ ∈ Set.Icc (0:ℝ) 1) (hn : (n:ℝ)*δ^2 ≤ 1/2) :
    (1+δ^2)^n ≤ 2 := by
  have ha : 0 ≤ 1 - δ^2 := by nlinarith [h.1,h.2]
  have hb : (1:ℝ)/2 ≤ (1-δ^2)^n := by
    rw [sub_eq_add_neg]
    apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ -(δ^2)) n)
    linarith
  have hu : (1+δ^2)^n * (1-δ^2)^n ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) (by nlinarith [sq_nonneg (δ^2)])
  nlinarith [show 0 ≤ (1+δ^2)^n by positivity]
end

section
/-- The two success intervals are disjoint strictly below half the separation. -/
theorem separated_output (μ : Measure ℝ) [IsProbabilityMeasure μ] {r : ℝ}
    (hr : r < 1/2) :
    μ.real (Set.Icc (0-r) (0+r)) + μ.real (Set.Icc (1-r) (1+r)) ≤ 1 := by
  have hd : Disjoint (Set.Icc (0-r) (0+r)) (Set.Icc (1-r) (1+r)) :=
    Set.disjoint_left.mpr fun _ ha hb => by linarith [ha.2,hb.1]
  rw [← measureReal_union hd measurableSet_Icc,← probReal_univ (μ := μ)]
  exact measureReal_mono (Set.subset_univ _)

/-- A pointwise comparison that also allows arbitrary randomization given the data. -/
theorem compare_output {a b p q : ℝ} (ha : 0 < a) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hs : p+q ≤ 1) : 4*(a*p + b*q) ≤ 4*a + b^2/a := by
  rw [← sub_le_iff_le_add', le_div_iff₀ ha]
  nlinarith [mul_nonneg (sq_nonneg (b-2*a)) hq,
    mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hq'),
    mul_le_mul_of_nonneg_left hs (sq_nonneg a)]
end

section
/-- To succeed at both separated values, the signal energy must exceed one half. -/
theorem sign_cost :
  ∀ {n : ℕ} (δ r : ℝ) (T : (Fin n → Bool) → Measure ℝ),
    (∀ ω, IsProbabilityMeasure (T ω)) → δ ∈ Set.Icc (0:ℝ) 1 →
    0 ≤ r → r < 1/2 →
    9/10 ≤ successAt 0 0 r T → 9/10 ≤ successAt δ 1 r T →
    1/2 < n * δ^2 := by
  intro n δ r T hT hd _ hr h0 h1
  by_contra! hn
  have hs := tape_small δ hd hn
  have hi : 4 * (successAt 0 0 r T + successAt δ 1 r T) ≤
      4 * (∑ ω : Fin n → Bool, tapeMass 0 ω) +
        ∑ ω : Fin n → Bool, tapeMass δ ω ^ 2 / tapeMass 0 ω := by
    unfold successAt
    rw [← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro ω _
    letI := hT ω
    apply compare_output (fair_positive ω) measureReal_nonneg _ (separated_output (T ω) hr)
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  rw [tape_total,tape_second] at hi
  linarith

/-- Closed balls of radius one half share a point that solves both problems without data. -/
theorem half_success :
  ∀ (n : ℕ) (δ : ℝ), δ ∈ Set.Icc (0:ℝ) 1 →
    ∃ T : (Fin n → Bool) → Measure ℝ, (∀ ω, T ω = Measure.dirac (1/2)) ∧
      successAt 0 0 (1/2) T = 1 ∧ successAt δ 1 (1/2) T = 1 := by
  intro n δ _
  refine ⟨fun _ => Measure.dirac (1/2),fun _ => rfl,?_,?_⟩
  · have h : (1:ℝ)/2 ∈ Set.Icc (0-1/2:ℝ) (0+1/2) := by norm_num
    simp only [successAt, Measure.real_def,Measure.dirac_apply_of_mem h,
      ENNReal.toReal_one,mul_one,tape_total]
  · have h : (1:ℝ)/2 ∈ Set.Icc (1-1/2:ℝ) (1+1/2) := by norm_num
    simp only [successAt, Measure.real_def,Measure.dirac_apply_of_mem h,
      ENNReal.toReal_one,mul_one,tape_total]

/-- The last batch needs more than half of m to the power H in samples. -/
theorem sign_scale :
  ∀ (m H n : ℕ) (r : ℝ) (T : (Fin n → Bool) → Measure ℝ),
    0 < m → 0 < H → (∀ ω, IsProbabilityMeasure (T ω)) →
    0 ≤ r → r < 1/2 →
    9/10 ≤ successAt 0 0 r T →
    9/10 ≤ successAt ((Real.sqrt m)⁻¹ ^ H) 1 r T →
    m^H < 2*n := by
  intro m H n r T hm _ hT hr hr' h0 h1
  have hms : 1 ≤ Real.sqrt m := Real.one_le_sqrt.mpr (by exact_mod_cast hm)
  have hd : (Real.sqrt m)⁻¹ ^ H ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hms)⟩
  have h := sign_cost _ _ T hT hd hr hr' h0 h1
  rw [pow_right_comm,inv_pow,Real.sq_sqrt (by positivity),inv_pow,← div_eq_mul_inv,
    div_lt_div_iff₀ (by norm_num) (by positivity)] at h
  have he : (m:ℝ)^H < 2*n := by linarith
  exact_mod_cast he
end

end BanditRLProof.FixedRegression

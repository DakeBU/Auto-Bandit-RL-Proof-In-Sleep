import BanditRLProof.OnlineEntropicLeader
import BanditRLProof.OnlineLocalNorms
/-!
Orabona v10, Section 7.5 and Equation (7.5), printed p. 110.
The auxiliary update on the orthant does not preserve mass.
For nonnegative feedback the weighted charge bounds the linear regret.
-/

open Set Finset BanditRL.OnlineGamma BanditRL.OnlineLearning.Leader
noncomputable section
namespace BanditRL.OnlineEntropy.KLBoundary

/-- Unnormalized exponential update on the nonnegative orthant. -/
def rawTilt {d : ℕ} (x g : Fin d → ℝ) (a : ℝ) (j : Fin d) : ℝ :=
  x j * Real.exp (-(g j) / a)

/-- Coordinate representation of the entropy differential at a strictly positive vector. -/
def entropySlope {d : ℕ} (x : Fin d → ℝ) (i : Fin d) : ℝ := Real.log (x i) + 1

section
theorem atom_positive (u v : ℝ) (hu : 0 ≤ u) (hv : 0 < v) (hne : u ≠ v) :
    0 < u * Real.log (u/v) - u + v := by
  rcases hu.eq_or_lt with h|h
  · rw [← h]
    simpa using hv
  have hi := Real.log_lt_sub_one_of_pos (div_pos hv h)
    (by rw [ne_eq,div_eq_iff h.ne',one_mul]; exact Ne.symm hne)
  rw [Real.log_div hv.ne' h.ne'] at hi
  have hl := mul_lt_mul_of_pos_left hi h
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ h.ne',mul_one] at hl
  rw [Real.log_div h.ne' hv.ne']
  linarith

theorem orthant_gap {d : ℕ} (u v : Fin d → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hv : ∀ i, 0 < v i) :
    0 ≤ divergence u v ∧ (divergence u v = 0 ↔ u = v) := by
  have hn (i : Fin d) : 0 ≤ u i * Real.log (u i / v i) - u i + v i := by
    by_cases he : u i = v i
    · simp [he,div_self (hv i).ne']
    exact (atom_positive _ _ (hu i) (hv i) he).le
  refine ⟨?_,?_,?_⟩
  · rw [(generalized_identity u v hu hv).2]
    exact Finset.sum_nonneg fun i _ => hn i
  · intro he
    rw [(generalized_identity u v hu hv).2] at he
    funext i
    by_contra h
    exact (atom_positive _ _ (hu i) (hv i) h).ne'
      ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp he i (Finset.mem_univ i))
  · rintro rfl
    simp [divergence]
end

section
theorem slope_formula {d : ℕ} (z : Fin d → ℝ) (hz : ∀ i, 0 < z i) :
    DifferentiableAt ℝ entropy z ∧
      (∀ v, fderiv ℝ entropy z v = ∑ i, entropySlope z i * v i) ∧
      DifferentiableAt ℝ entropySlope z ∧
      ∀ v i, fderiv ℝ entropySlope z v i = v i / z i := by
  have he : entropy (d := d) = weightedEntropy (fun _ => 1) := by
    funext u
    simp only [weightedEntropy,entropy,one_mul]
  have hi (i : Fin d) : HasFDerivAt (fun u : Fin d → ℝ => Real.log (u i) + 1)
      ((z i)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) z :=
    (HasDerivAt.comp_hasFDerivAt (f := fun u : Fin d → ℝ => u i)
    z (Real.hasDerivAt_log (hz i).ne') (hasFDerivAt_apply i z)).add_const 1
  have h : HasFDerivAt entropySlope
      (ContinuousLinearMap.pi (fun i => (z i)⁻¹ •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i)) z :=
    hasFDerivAt_pi.mpr hi
  rw [he]
  have hd := weightedEntropy_differential (fun _ => 1) z hz
  refine ⟨hd.1,fun v => ?_,h.differentiableAt,fun v i => ?_⟩
  · simp only [hd.2,one_mul,entropySlope]
  · rw [h.fderiv]
    change (z i)⁻¹ * v i = _
    rw [div_eq_inv_mul]

theorem slope_inverse {d : ℕ} (z : Fin d → ℝ) (hz : ∀ i, 0 < z i) :
    (fderiv ℝ entropySlope z).IsInvertible ∧
    ∀ v i, (fderiv ℝ entropySlope z).inverse v i = v i * z i := by
  let H := fderiv ℝ entropySlope z
  have hd := (slope_formula z hz).2.2.2
  have hs : Function.Surjective H.toLinearMap := by
    intro v
    refine ⟨fun i => v i * z i,?_⟩
    funext i
    change fderiv ℝ entropySlope z _ i = _
    rw [hd,mul_div_cancel_right₀ _ (hz i).ne']
  have hb : Function.Bijective H.toLinearMap :=
    ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩
  have hi : H.IsInvertible := ⟨(LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv,rfl⟩
  refine ⟨hi,fun v i => ?_⟩
  have he := congrFun (hi.self_apply_inverse v) i
  unfold H at he
  rw [hd] at he
  exact (div_eq_iff (hz i).ne').mp he
end

section
theorem tilt_positive {d : ℕ} (x g : Fin d → ℝ) (a : ℝ) (hx : ∀ i, 0 < x i) :
    ∀ i, 0 < rawTilt x g a i :=
  fun i => mul_pos (hx i) (Real.exp_pos _)

theorem tilt_identity {d : ℕ} (x g u : Fin d → ℝ) (a : ℝ) (hx : ∀ i, 0 < x i)
    (ha : 0 < a) (hu : ∀ i, 0 ≤ u i) :
    (∑ i, g i * u i) + a * divergence u x =
      a * divergence u (rawTilt x g a) + a * ∑ i, (x i - rawTilt x g a i) := by
  rw [(generalized_identity u x hu hx).2,
    (generalized_identity u _ hu (tilt_positive x g a hx)).2]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : u i = 0
  · rw [h]
    ring
  rw [Real.log_div h (hx i).ne',Real.log_div h (tilt_positive x g a hx i).ne',rawTilt,
    Real.log_mul (hx i).ne' (Real.exp_pos _).ne',Real.log_exp]
  field_simp
  ring

theorem raw_minimum :
  ∀ {d : ℕ} (x g : Fin d → ℝ) (a : ℝ), (∀ i, 0 < x i) → 0 < a →
    let V := {z : Fin d → ℝ | ∀ i, 0 ≤ z i}
    let F := fun z => (∑ i, g i * z i) + a * divergence z x
    {z | z ∈ V ∧ IsMinOn F V z} = {rawTilt x g a} := by
  intro d x g a hx ha V F
  let y := rawTilt x g a
  have hp : ∀ i, 0 < y i := tilt_positive x g a hx
  have hy : y ∈ V := fun i => (hp i).le
  have he (z : Fin d → ℝ) (hz : z ∈ V) :
      F z = a * divergence z y + a * ∑ i, (x i - y i) := tilt_identity _ _ _ _ hx ha hz
  have h0 : divergence y y = 0 := (orthant_gap y y hy hp).2.mpr rfl
  ext z
  rw [Set.mem_setOf_eq,Set.mem_singleton_iff,isMinOn_iff]
  constructor
  · rintro ⟨hz,h⟩
    have ht := h y hy
    rw [he z hz,he y hy,h0,add_le_add_iff_right,mul_le_mul_iff_right₀ ha] at ht
    exact (orthant_gap z y hz hp).2.mp (le_antisymm ht (orthant_gap z y hz hp).1)
  · intro h
    change z = y at h
    rw [h]
    refine ⟨hy,fun u hu => ?_⟩
    rw [he y hy,he u hu,h0,add_le_add_iff_right,mul_le_mul_iff_right₀ ha]
    exact (orthant_gap u y hu hp).1
end

section
theorem tilt_segment {d : ℕ} (x g : Fin d → ℝ) (a : ℝ) (hx : ∀ i, 0 < x i)
    (hg : ∀ i, 0 ≤ g i) (ha : 0 < a) (z : Fin d → ℝ)
    (hz : z ∈ segment ℝ x (rawTilt x g a)) :
    ∀ i, 0 < z i ∧ z i ≤ x i := by
  obtain ⟨r,s,hr,hs,he,rfl⟩ := hz
  intro i
  have h : rawTilt x g a i ≤ x i := by
    apply mul_le_of_le_one_right (hx i).le
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hg i)) ha.le)
  change 0 < r*x i + s*rawTilt x g a i ∧ r*x i + s*rawTilt x g a i ≤ x i
  have hp := tilt_positive x g a hx i
  constructor
  · nlinarith [mul_nonneg hr (sub_nonneg.mpr h)]
  · nlinarith [mul_nonneg hs (sub_nonneg.mpr h)]

theorem weighted_square {d : ℕ} (g x : Fin d → ℝ)
    (hx : ∀ i, 0 ≤ x i) (sx : (∑ i, x i) = 1) :
    (∑ i, g i ^ 2 * x i) ≤ ‖g‖^2 := by
  calc
    _ ≤ ∑ i, ‖g‖^2 * x i := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_right _ (hx i)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using norm_le_pi_norm g i) _
    _ = _ := by rw [← Finset.mul_sum,sx,mul_one]

theorem entropy_curvature :
  ∀ {d : ℕ} (x g : Fin d → ℝ) (a : ℝ), (∀ i, 0 < x i) →
    (∑ i, x i) = 1 → (∀ i, 0 ≤ g i) → 0 < a →
    ∀ z ∈ segment ℝ x (rawTilt x g a), (∀ i, 0 < z i) ∧
      DifferentiableAt ℝ entropy z ∧
      (∀ v, fderiv ℝ entropy z v = ∑ i, entropySlope z i * v i) ∧
      DifferentiableAt ℝ entropySlope z ∧
      (∀ v i, fderiv ℝ entropySlope z v i = v i / z i) ∧
      (fderiv ℝ entropySlope z).IsInvertible ∧
      (∑ i, g i * (fderiv ℝ entropySlope z).inverse g i) = (∑ i, g i ^ 2 * z i) ∧
      (∑ i, g i ^ 2 * z i) ≤ (∑ i, g i ^ 2 * x i) ∧
      (∑ i, g i ^ 2 * x i) ≤ ‖g‖^2 := by
  intro d x g a hx sx hg ha z hz
  have hs := tilt_segment x g a hx hg ha z hz
  have hp : ∀ i, 0 < z i := fun i => (hs i).1
  obtain ⟨h₁,h₂,h₃,h₄⟩ := slope_formula z hp
  obtain ⟨hi,hv⟩ := slope_inverse z hp
  refine ⟨hp,h₁,h₂,h₃,h₄,hi,?_,?_,weighted_square g x (fun i => (hx i).le) sx⟩
  · apply Finset.sum_congr rfl
    intro i _
    rw [hv]
    ring
  · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i).2 (sq_nonneg _)
end

section
theorem exponential_remainder (b : ℝ) (hb : 0 ≤ b) :
    Real.exp (-b) ≤ 1 - b + b^2 / 2 := by
  let f (t : ℝ) := Real.exp (-b*t)
  have hp (t : ℝ) : HasDerivAt f (-b * f t) t := by
    simpa [f,mul_comm] using ((hasDerivAt_id' t).const_mul (-b)).exp
  have hq (t : ℝ) : HasDerivAt (fun s => -b * f s) (b^2 * f t) t := by
    convert (hp t).const_mul (-b) using 1
    ring
  obtain ⟨t,ht,h⟩ := line_remainder _ _ _ hp hq
  have he : f t ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) ht.1.le)
  have h' := mul_le_mul_of_nonneg_left he (sq_nonneg b)
  have h0 : f 0 = 1 := by simp [f]
  have h1 : f 1 = Real.exp (-b) := by simp [f]
  rw [h0,h1] at h
  linarith

theorem tilt_cost (x g a : ℝ) (hx : 0 ≤ x) (hg : 0 ≤ g) (ha : 0 < a) :
    g*x - a*(x-x*Real.exp (-g/a)) ≤ g^2*x/(2*a) := by
  have h := exponential_remainder (g/a) (div_nonneg hg ha.le)
  rw [neg_div]
  calc
    _ ≤ g*x - a*(x-x*(1-g/a+(g/a)^2/2)) := by
      gcongr
    _ = _ := by field_simp; ring
end

section
theorem weighted_cost {d : ℕ} (u p g : Fin d → ℝ) (hu : u ∈ nonnegativeMassSimplex d 1)
    (hp : ∀ j, 0 < p j) (sp : (∑ j, p j) = 1) (a : ℝ) (ha : 0 < a)
    (hg : ∀ j, 0 ≤ g j) :
    (∑ j, g j * (p j-u j)) - a * finiteKL u p ≤ (∑ j, g j ^ 2 * p j) / (2*a) := by
  have he := tilt_identity p g u a hp ha hu.1
  rw [simplex_identity _ _ hu.1 hp hu.2 sp] at he
  have hn := mul_nonneg ha.le (orthant_gap u _ hu.1 (tilt_positive p g a hp)).1
  have h : (∑ j, g j * p j) - a * (∑ j, (p j - rawTilt p g a j)) ≤
      (∑ j, g j ^ 2 * p j) / (2*a) := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.sum_div]
    exact Finset.sum_le_sum fun j _ => tilt_cost _ _ _ (hp j).le (hg j) ha
  simp only [mul_sub,Finset.sum_sub_distrib]
  linarith

theorem weighted_regret :
  ∀ {d : ℕ} [NeZero d] (a : ℕ → ℝ) (g : ℕ → Fin d → ℝ) (T : ℕ),
    0 < T → (∀ i < T, 0 < a i) → Monotone a → (∀ i < T, ∀ j, 0 ≤ g i j) →
    ∀ u ∈ nonnegativeMassSimplex d 1,
      (∑ i ∈ range T, ∑ j, g i j * (egPredict a g i j - u j)) ≤
        a (T-1) * (entropy u + Real.log d) +
          ∑ i ∈ range T, (∑ j, (g i j)^2 * egPredict a g i j) / (2*a i) := by
  intro d _ a g T hT ha hm hg
  apply entropy_transfer a g T
    (fun i => (∑ j, (g i j)^2 * egPredict a g i j) / (2*a i)) hT ha hm
  intro i hi u hu
  have hp := eg_mass a g i
  exact weighted_cost u _ _ hu hp.2 hp.1.2 _ (ha i hi) (hg i hi)
end

end BanditRL.OnlineEntropy.KLBoundary

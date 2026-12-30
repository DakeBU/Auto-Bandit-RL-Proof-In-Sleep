import BanditRLProof.OnlineWeightPath

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, pp. 124–125, Theorem 7.35 (sufficiency only) and Example 7.36.
Compute the second derivative of the exponential score and check its sign on open chords.
-/

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader BanditRLProof.OFUL

noncomputable section

namespace BanditRL.OnlineLearning.ExpConcavity

def weightRate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (a : ℝ) (f : E → ℝ) (x y : E) (t : ℝ) : ℝ :=
  -a * Real.exp (-a * f (weightPath x y t)) * weightSlope f x y t

theorem weight_rate_deriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (a : ℝ) {f : E → ℝ} {x y : E} {t : ℝ}
    (hd : DifferentiableAt ℝ f (weightPath x y t)) :
    HasDerivAt (fun s => Real.exp (-a * f (weightPath x y s))) (weightRate a f x y t) t := by
  have h := ((weight_slope_deriv hd).const_mul (-a)).exp
  simpa only [weightRate,Function.comp_apply,mul_assoc,mul_left_comm,mul_comm] using h

theorem weight_second_deriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (a : ℝ) {f : E → ℝ} {x y : E} {t : ℝ}
    (hd : DifferentiableAt ℝ f (weightPath x y t))
    (hg : DifferentiableAt ℝ (gradient f) (weightPath x y t)) :
    HasDerivAt (weightRate a f x y)
      (a * Real.exp (-a * f (weightPath x y t)) *
        (a * (weightSlope f x y t)^2 - weightBend f x y t)) t := by
  have h := ((weight_rate_deriv a hd).const_mul (-a)).mul (weight_bend_deriv hg)
  convert h using 1
  unfold weightRate
  ring

theorem concave_on_unit_iff {g p q : ℝ → ℝ}
    (hp : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (p t) t)
    (hq : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt p (q t) t) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) g ↔ ∀ t ∈ Ioo (0:ℝ) 1, q t ≤ 0 := by
  constructor
  · intro h t ht
    have ant : AntitoneOn p (Icc (0:ℝ) 1) := by
      intro s hs u hu hsu
      rw [← (hp s hs).deriv, ← (hp u hu).deriv]
      exact h.antitoneOn_deriv (fun r hr => (hp r hr).differentiableAt) hs hu hsu
    have H : derivWithin p (Icc (0:ℝ) 1) t ≤ 0 := ant.derivWithin_nonpos
    rwa [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), (hq t ht).deriv] at H
  · intro h
    refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := p) (f'' := q) (convex_Icc _ _)
      (fun t ht => (hp t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hp t (interior_subset ht)).hasDerivWithinAt) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hq t ht).hasDerivWithinAt
    · rwa [interior_Icc]

theorem weight_path_criterion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} (hV : Convex ℝ V) {a : ℝ} (ha : 0 < a)
    {f : E → ℝ} (hd : ∀ z ∈ V, DifferentiableAt ℝ f z)
    (hg : ∀ z ∈ V, DifferentiableAt ℝ (gradient f) z) :
    ConcaveOn ℝ V (fun z => Real.exp (-a * f z)) ↔
    ∀ x ∈ V, ∀ y ∈ V, ∀ t ∈ Ioo (0 : ℝ) 1,
      a * (weightSlope f x y t)^2 ≤ weightBend f x y t := by
  rw [concave_on_paths hV]
  refine forall_congr' fun x => forall_congr' fun hx => forall_congr' fun y =>
    forall_congr' fun hy => ?_
  have mem : ∀ t ∈ Icc (0:ℝ) 1, weightPath x y t ∈ V :=
    fun _ ht => weight_path_mem hV hx hy ht
  let q (t : ℝ) := a * Real.exp (-a * f (weightPath x y t)) *
    (a * (weightSlope f x y t)^2 - weightBend f x y t)
  have hq : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (weightRate a f x y) (q t) t := by
    intro t ht
    have hz := mem t (Ioo_subset_Icc_self ht)
    exact weight_second_deriv a (hd _ hz) (hg _ hz)
  refine (concave_on_unit_iff (g := (fun z => Real.exp (-a * f z)) ∘ weightPath x y)
    (fun t ht => weight_rate_deriv a (hd _ (mem t ht))) hq).trans ?_
  refine forall_congr' fun t => forall_congr' fun _ => ?_
  have hpos := mul_pos ha (Real.exp_pos (-a * f (weightPath x y t)))
  dsimp only [q]
  rw [← mul_zero (a * Real.exp (-a * f (weightPath x y t))),mul_le_mul_iff_right₀ hpos,
    sub_nonpos]

end BanditRL.OnlineLearning.ExpConcavity

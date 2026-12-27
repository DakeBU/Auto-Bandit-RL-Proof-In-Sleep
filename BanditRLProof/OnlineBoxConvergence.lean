import BanditRLProof.OnlineBoxSamplingRate

/-!
Francesco Orabona, arXiv 1912.13213v10, Sections 3.1 and 4.2.4, pp. 24, 46–48.
Lower-bound the expected gap by zero when the reference is no higher than any feasible value. For a feasible minimizer the expected gap of the average tends to zero.
-/

open MeasureTheory ProbabilityTheory Finset Set Filter
open BanditRL.OnlineConvex BanditRL.OnlineSubgradientPolicy BanditRL.OnlineTraining
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace BanditRL.OnlineAdaGrad

theorem sample_box_min_nonneg {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (x₁ : EuclideanSpace ℝ ι) (hx : ∀ i, x₁ i ∈ Icc (a i) (b i))
    {N : ℕ} [NeZero N] (f : EuclideanSpace ℝ ι → Fin N → ℝ)
    (u : EuclideanSpace ℝ ι)
    (hm : ∀ z : EuclideanSpace ℝ ι, (∀ i, z i ∈ Icc (a i) (b i)) →
      empirical f u ≤ empirical f z)
    {T : ℕ} (ht : 0 < T) :
    0 ≤ boxExpectedGap a b x₁ f T u := by
  let P := Measure.pi (fun _ : Fin T => (PMF.uniformOfFintype (Fin N)).toMeasure)
  let v := fun ω : Fin T → Fin N => empirical f
    ((range T).centerMass (fun _ => (1 : ℝ)) (boxSample a b x₁ f ω))
  have h : (fun _ => empirical f u) ≤ v :=
    fun ω => hm _ (sample_box_average a b x₁ hx f ht ω)
  apply sub_nonneg.mpr
  simpa using (integral_mono (μ := P) (integrable_const _) Integrable.of_finite h)

theorem sample_box_converges {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (x₁ : EuclideanSpace ℝ ι) (hx : ∀ i, x₁ i ∈ Icc (a i) (b i))
    {N : ℕ} [NeZero N] (f : EuclideanSpace ℝ ι → Fin N → ℝ)
    (hs : ∀ j, SourceProper (fun z => (f z j : EReal)) ∧
      ∀ z : EuclideanSpace ℝ ι, (∀ i, z i ∈ Icc (a i) (b i)) →
        (SourceSubdifferential (fun w => (f w j : EReal)) z).Nonempty)
    (hf : Measurable (fun z : EuclideanSpace ℝ ι × Fin N => f z.1 z.2))
    (hc : ∀ j, IsConvexExtended (fun z => (f z j : EReal)))
    (G : ι → ℝ) (hG : ∀ i, 0 ≤ G i)
    (hb : ∀ j, ∀ z : EuclideanSpace ℝ ι, (∀ i, z i ∈ Icc (a i) (b i)) →
      ∀ g ∈ SourceSubdifferential (fun w => (f w j : EReal)) z, ∀ i, |g i| ≤ G i)
    (u : EuclideanSpace ℝ ι) (hu : ∀ i, u i ∈ Icc (a i) (b i))
    (hm : ∀ z : EuclideanSpace ℝ ι, (∀ i, z i ∈ Icc (a i) (b i)) →
      empirical f u ≤ empirical f z) :
    Tendsto (fun T => boxExpectedGap a b x₁ f T u) atTop (nhds 0) := by
  have lim : Tendsto (fun T : ℕ => Real.sqrt (T : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have h := tendsto_const_nhds (f := atTop (α := ℕ)) (x := Real.sqrt 2 * (∑ i, (b i - a i) * G i))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h.div_atTop lim)
    ((eventually_gt_atTop 0).mono fun _ ht => sample_box_min_nonneg a b x₁ hx f u hm ht)
    ((eventually_gt_atTop 0).mono fun _ ht => sample_box_rate a b x₁ hx f hs hf hc G hG hb u hu ht)

end BanditRL.OnlineAdaGrad

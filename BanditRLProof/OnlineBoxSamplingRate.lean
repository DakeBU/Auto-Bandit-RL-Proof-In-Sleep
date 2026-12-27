import BanditRLProof.OnlineBoxEmpirical

/-!
Francesco Orabona, arXiv 1912.13213v10, Sections 3.1 and 4.2.4, pp. 24, 46–48.
Apply Theorem 4.32 pathwise with one cap for each coordinate, then take expectations. This is a derived illustration of Remark 4.34.
-/

open MeasureTheory ProbabilityTheory Finset Set Filter
open BanditRL.OnlineConvex BanditRL.OnlineSubgradientPolicy BanditRL.OnlineTraining
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace BanditRL.OnlineAdaGrad

theorem coordinate_energy_cap (y : ℕ → ℝ) (T : ℕ) (G : ℝ) (hG : 0 ≤ G)
    (hy : ∀ t < T, |y t| ≤ G) :
    Real.sqrt (∑ t ∈ range T, (y t)^2) ≤ G * Real.sqrt (T : ℝ) := by
  have h : (∑ t ∈ range T, (y t)^2) ≤ G^2 * (T : ℝ) := by
    calc
      _ ≤ ∑ _t ∈ range T, G^2 := Finset.sum_le_sum fun t ht => by
        rw [← sq_abs (y t)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hy t (mem_range.mp ht)) 2
      _ = _ := by simp [mul_comm]
  exact (Real.sqrt_le_sqrt h).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hG])

theorem box_tape_bound {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (x₁ : EuclideanSpace ℝ ι) (hx : ∀ i, x₁ i ∈ Icc (a i) (b i))
    {N : ℕ} [NeZero N] (f : EuclideanSpace ℝ ι → Fin N → ℝ)
    (hs : ∀ j, SourceProper (fun z => (f z j : EReal)) ∧
      ∀ z : EuclideanSpace ℝ ι, (∀ i, z i ∈ Icc (a i) (b i)) →
        (SourceSubdifferential (fun w => (f w j : EReal)) z).Nonempty)
    (hc : ∀ j, IsConvexExtended (fun z => (f z j : EReal)))
    (G : ι → ℝ) (hG : ∀ i, 0 ≤ G i)
    (hb : ∀ j, ∀ z : EuclideanSpace ℝ ι, (∀ i, z i ∈ Icc (a i) (b i)) →
      ∀ g ∈ SourceSubdifferential (fun w => (f w j : EReal)) z, ∀ i, |g i| ≤ G i)
    {T : ℕ} (ω : Fin T → Fin N) (u : EuclideanSpace ℝ ι) (hu : ∀ i, u i ∈ Icc (a i) (b i)) :
    boxTapeRegret a b x₁ f ω u ≤
      Real.sqrt 2 * (∑ i, (b i - a i) * G i) * Real.sqrt (T : ℝ) := by
  let L := tapeLoss f (fun _ => 1) ω
  let g := boxResponse a b x₁ L canonicalPolicy
  have obs (t : ℕ) (h : t < T) : L t = fun z => (f z (ω ⟨t,h⟩) : EReal) := by
    funext z
    simp only [L,tapeLoss,dif_pos h,one_mul]
  have sub : ∀ t < T, SourceProper (L t) ∧
      ∀ z : EuclideanSpace ℝ ι, (∀ i, z i ∈ Icc (a i) (b i)) →
        (SourceSubdifferential (L t) z).Nonempty := by
    intro t ht
    rw [obs t ht]
    exact hs _
  have cv (t : ℕ) (h : t < T) : IsConvexExtended (L t) := by
    rw [obs t h]
    exact hc _
  have legal := canonical_box_legal a b x₁ hx L T sub
  have cap (i : ι) (t : ℕ) (h : t < T) : |g t i| ≤ G i := by
    have ok : g t ∈ SourceSubdifferential (L t) (boxPath a b x₁ g t) := legal t h
    rw [obs t h] at ok
    exact hb _ _ (box_path_feasible a b x₁ g hx t) _ ok i
  apply (source_theorem4_32 a b x₁ g hx L T cv sub legal u hu).trans
  rw [mul_assoc,Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Real.sqrt_nonneg _)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (coordinate_energy_cap (fun t => g t i) T (G i) (hG i) (cap i))
    (sub_nonneg.mpr ((hx i).1.trans (hx i).2))

theorem sample_box_rate {ι : Type*} [Fintype ι] (a b : ι → ℝ)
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
    {T : ℕ} (ht : 0 < T) :
    boxExpectedGap a b x₁ f T u ≤
      Real.sqrt 2 * (∑ i, (b i - a i) * G i) / Real.sqrt (T : ℝ) := by
  let P := Measure.pi (fun _ : Fin T => (PMF.uniformOfFintype (Fin N)).toMeasure)
  let B := Real.sqrt 2 * (∑ i, (b i - a i) * G i)
  let r := fun ω : Fin T → Fin N => boxTapeRegret a b x₁ f ω u
  have h : (∫ ω, r ω ∂P) ≤ B * Real.sqrt (T : ℝ) := by
    have le : r ≤ fun _ => B * Real.sqrt (T : ℝ) :=
      fun ω => box_tape_bound a b x₁ hx f hs hc G hG hb ω u hu
    simpa using (integral_mono (μ := P) Integrable.of_finite (integrable_const _) le)
  have hT : (0:ℝ) < T := Nat.cast_pos.mpr ht
  apply (sample_box_conversion a b x₁ hx f hs hf ht u hu).trans
  refine (div_le_div_of_nonneg_right h hT.le).trans_eq ?_
  rw [div_eq_div_iff hT.ne' (Real.sqrt_pos.mpr hT).ne',mul_assoc,Real.mul_self_sqrt hT.le]

end BanditRL.OnlineAdaGrad

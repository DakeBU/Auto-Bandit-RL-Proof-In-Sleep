import BanditRLProof.OnlineBoxSample

/-!
Francesco Orabona, arXiv 1912.13213v10, Sections 3.1 and 4.2.4, pp. 24, 46–48.
Use a fixed loss family with uniform independent draws and apply Theorem 3.1 to the box decisions. Report a separate counterexample for an anticipatory decision in the tests.
-/

open MeasureTheory ProbabilityTheory Finset Set Filter
open BanditRL.OnlineConvex BanditRL.OnlineSubgradientPolicy BanditRL.OnlineTraining
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace BanditRL.OnlineAdaGrad

def boxTapeRegret {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (x₁ : EuclideanSpace ℝ ι) {N : ℕ} [NeZero N] (f : EuclideanSpace ℝ ι → Fin N → ℝ)
    {T : ℕ} (ω : Fin T → Fin N) (u : EuclideanSpace ℝ ι) : ℝ :=
  (∑ t ∈ range T, (tapeLoss f (fun _ => 1) ω t (boxSample a b x₁ f ω t)).toReal) -
    (∑ t ∈ range T, (tapeLoss f (fun _ => 1) ω t u).toReal)

def boxExpectedGap {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (x₁ : EuclideanSpace ℝ ι) {N : ℕ} [NeZero N] (f : EuclideanSpace ℝ ι → Fin N → ℝ)
    (T : ℕ) (u : EuclideanSpace ℝ ι) : ℝ :=
  (∫ ω : Fin T → Fin N, empirical f ((range T).centerMass (fun _ => (1 : ℝ)) (boxSample a b x₁ f ω))
    ∂Measure.pi (fun _ : Fin T => (PMF.uniformOfFintype (Fin N)).toMeasure)) - empirical f u

theorem box_tape_cost {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (x₁ : EuclideanSpace ℝ ι) {N : ℕ} [NeZero N] (f : EuclideanSpace ℝ ι → Fin N → ℝ)
    {T : ℕ} (ω : Fin T → Fin N) (u : EuclideanSpace ℝ ι) :
    boxTapeRegret a b x₁ f ω u =
      ∑ t ∈ range T, (f (boxSample a b x₁ f ω t) (if h : t < T then ω ⟨t,h⟩ else 0) -
        f u (if h : t < T then ω ⟨t,h⟩ else 0)) := by
  simp only [boxTapeRegret, tapeLoss, one_mul, EReal.toReal_coe, sum_sub_distrib]

theorem sample_box_conversion {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (x₁ : EuclideanSpace ℝ ι) (hx : ∀ i, x₁ i ∈ Icc (a i) (b i))
    {N : ℕ} [NeZero N] (f : EuclideanSpace ℝ ι → Fin N → ℝ)
    (hs : ∀ j, SourceProper (fun z => (f z j : EReal)) ∧
      ∀ z : EuclideanSpace ℝ ι, (∀ i, z i ∈ Icc (a i) (b i)) →
        (SourceSubdifferential (fun w => (f w j : EReal)) z).Nonempty)
    (hf : Measurable (fun z : EuclideanSpace ℝ ι × Fin N => f z.1 z.2))
    {T : ℕ} (ht : 0 < T) (u : EuclideanSpace ℝ ι) (hu : ∀ i, u i ∈ Icc (a i) (b i)) :
    boxExpectedGap a b x₁ f T u ≤
      (∫ ω : Fin T → Fin N, boxTapeRegret a b x₁ f ω u
        ∂Measure.pi (fun _ : Fin T => (PMF.uniformOfFintype (Fin N)).toMeasure)) / (T : ℝ) := by
  obtain ⟨V,hV⟩ := box_as_domain a b x₁ hx
  let ρ := (PMF.uniformOfFintype (Fin N)).toMeasure
  let P := Measure.pi (fun _ : Fin T => ρ)
  let Z := fun (t : ℕ) (ω : Fin T → Fin N) => if h : t < T then ω ⟨t,h⟩ else 0
  let X := fun (t : ℕ) (ω : Fin T → Fin N) => boxSample a b x₁ f ω t
  have draw : iIndepFun (fun j : Fin T => Z j.val) P := by
    have e : (fun j : Fin T => Z j.val) = (fun j (ω : Fin T → Fin N) => ω j) := by
      funext j ω
      simp [Z,j.isLt]
    rw [e]
    exact iIndepFun_pi (μ := fun _ : Fin T => ρ) (X := fun _ => id)
      (fun _ => aemeasurable_id)
  have law (t : ℕ) (h : t < T) : P.map (Z t) = ρ := by
    have e : Z t = fun (ω : Fin T → Fin N) => ω ⟨t,h⟩ := by
      funext ω
      simp only [Z,dif_pos h]
    rw [e]
    exact (measurePreserving_eval (fun _ : Fin T => ρ) ⟨t,h⟩).map_eq
  have past : ∀ t < T, ∃ A : Unit × (Fin t → Fin N) → EuclideanSpace ℝ ι, Measurable A ∧
      ∀ ω, X t ω = A ((),fun j => Z j.val ω) := by
    intro t h
    let fill := fun (v : Fin t → Fin N) (j : Fin T) =>
      if h : j.val < t then v ⟨j.val,h⟩ else 0
    refine ⟨fun r => X t (fill r.2),Measurable.of_discrete,?_⟩
    intro ω
    apply sample_box_prefix a b x₁ f t h.le
    intro j hj
    simp only [fill,dif_pos hj,Z,dif_pos j.isLt]
  have hv (j : Fin N) : SubdifferentiableOn V (fun z => (f z j : EReal)) :=
    ⟨(hs j).1,fun x hx' => (hs j).2 x ((hV _).mp hx')⟩
  have hplay : ∀ᵐ ω ∂P, ∀ t < T, X t ω ∈ V.carrier :=
    Filter.Eventually.of_forall fun ω t _ => (hV _).mpr (sample_box_feasible a b x₁ hx f ω t)
  have h := (BanditRL.OnlineToBatch.theorem_3_1 (P := P) (ρ := ρ)
    V (fun x j => (f x j : EReal)) hv (by simpa only [EReal.toReal_coe] using hf)
    (fun _ _ => Integrable.of_finite) (fun _ => ()) Z X measurable_const
    (fun _ _ => Measurable.of_discrete) draw (indepFun_const_left _ _) past law
    (fun _ => 1) ht (fun _ _ => zero_lt_one) hplay (fun _ _ => Integrable.of_finite)
    Integrable.of_finite u ((hV _).mpr hu)).2.2
  have mean (x : EuclideanSpace ℝ ι) : (∫ j, f x j ∂ρ) = empirical f x := uniform_mean (f x)
  have he (ω : Fin T → Fin N) :
      BanditRL.OnlineLearning.comparatorRegret (fun t x => f x (Z t ω))
        (fun t => X t ω) u T = boxTapeRegret a b x₁ f ω u := by
    rw [BanditRL.OnlineLearning.comparatorRegret_eq_sum,box_tape_cost]
  simp only [EReal.toReal_coe,one_mul,mean,he,sum_const,card_range,nsmul_eq_mul,mul_one] at h
  exact sub_le_iff_le_add'.mpr h

end BanditRL.OnlineAdaGrad

import BanditRLProof.OnlineProjectedSampling

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 3.1 and Example 4.12, pp. 24 and 37–38.
Theorem 3.1 for arbitrary projected steps and a finite sample family. Independent uniform draws permit repetitions. Use the pre-update prediction in the average.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace BanditRL.OnlineTraining

theorem projected_conversion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (V : Domain (E := E)) {N T : ℕ} [NeZero N] (f : E → Fin N → ℝ)
    (hs : ∀ i, SubdifferentiableOn fullSpace (fun x => (f x i : EReal)))
    (hf : Measurable (fun r : E × Fin N => f r.1 r.2)) (ht : 0 < T)
    (α : ℕ → ℝ) (ha : ∀ t < T, 0 < α t) (η : ℕ → ℝ)
    (x₁ : E) (hx : x₁ ∈ V.carrier) (p : SupportPolicy (E := E)) (u : E) (hu : u ∈ V.carrier) :
    projectedGap V f α η x₁ p T u ≤
      (∫ ω : Fin T → Fin N, regret V η (tapeLoss f α ω) x₁ p u T
        ∂Measure.pi (fun _ : Fin T => (PMF.uniformOfFintype (Fin N)).toMeasure)) /
        (∑ t ∈ range T, α t) := by
  let ρ := (PMF.uniformOfFintype (Fin N)).toMeasure
  let P := Measure.pi (fun _ : Fin T => ρ)
  let Z := fun (t : ℕ) (ω : Fin T → Fin N) => if h : t < T then ω ⟨t,h⟩ else 0
  let X := fun (t : ℕ) (ω : Fin T → Fin N) => output V η (tapeLoss f α ω) x₁ p t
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
  have past : ∀ t < T, ∃ A : Unit × (Fin t → Fin N) → E, Measurable A ∧
      ∀ ω, X t ω = A ((),fun j => Z j.val ω) := by
    intro t h
    let fill := fun (v : Fin t → Fin N) (j : Fin T) =>
      if h : j.val < t then v ⟨j.val,h⟩ else 0
    refine ⟨fun r => X t (fill r.2),Measurable.of_discrete,?_⟩
    intro ω
    apply projected_prefix V f α η x₁ p t h.le
    intro i hi
    simp only [fill,dif_pos hi,Z,dif_pos i.isLt]
  have hv (i : Fin N) : SubdifferentiableOn V (fun x => (f x i : EReal)) :=
    ⟨(hs i).1,fun x _ => (hs i).2 x (Set.mem_univ _)⟩
  have hplay : ∀ᵐ ω ∂P, ∀ t < T, X t ω ∈ V.carrier :=
    Filter.Eventually.of_forall fun ω t _ => output_mem V η (tapeLoss f α ω) x₁ p hx t
  have h := (BanditRL.OnlineToBatch.theorem_3_1 (P := P) (ρ := ρ)
    V (fun x i => (f x i : EReal)) hv (by simpa only [EReal.toReal_coe] using hf)
    (fun _ _ => Integrable.of_finite) (fun _ => ()) Z X measurable_const
    (fun _ _ => Measurable.of_discrete) draw (indepFun_const_left _ _) past law α ht ha
    hplay (fun _ _ => Integrable.of_finite) Integrable.of_finite u hu).2.2
  have mean (x : E) : (∫ i, f x i ∂ρ) = empirical f x := uniform_mean (f x)
  have he (ω : Fin T → Fin N) :
      BanditRL.OnlineLearning.comparatorRegret (fun t x => α t * f x (Z t ω))
        (fun t => X t ω) u T = regret V η (tapeLoss f α ω) x₁ p u T := by
    rw [BanditRL.OnlineLearning.comparatorRegret_eq_sum]
    simp only [regret,tapeLoss,EReal.toReal_coe,X,Z]
  simp only [EReal.toReal_coe,mean,he] at h
  exact sub_le_iff_le_add'.mpr h

theorem projected_weighted {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (V : Domain (E := E)) {N T : ℕ} [NeZero N] (f : E → Fin N → ℝ)
    (hs : ∀ i, SubdifferentiableOn fullSpace (fun x => (f x i : EReal)))
    (hf : Measurable (fun r : E × Fin N => f r.1 r.2)) (ht : 0 < T)
    (μ : ℝ) (hm : 0 < μ) (hc : ∀ i, curvature (fun x => (f x i : EReal)) V.carrier μ)
    (G : ℝ) (hb : ∀ i, ∀ x ∈ V.carrier,
      ∀ g ∈ SourceSubdifferential (fun z => (f z i : EReal)) x, ‖g‖ ≤ G)
    (α : ℕ → ℝ) (ha : ∀ t < T, 0 < α t)
    (p : SupportPolicy (E := E)) (hp : OracleLaw V p)
    (x₁ : E) (hx : x₁ ∈ V.carrier) (u : E) (hu : u ∈ V.carrier) :
    projectedGap V f α (curvedStep (fun i => α i * μ)) x₁ p T u ≤
      ((∑ t ∈ range T, (α t * G)^2 / (∑ i ∈ range (t+1), α i * μ)) / 2) /
        (∑ t ∈ range T, α t) := by
  let η := curvedStep (fun i => α i * μ)
  let P := Measure.pi (fun _ : Fin T => (PMF.uniformOfFintype (Fin N)).toMeasure)
  let r := fun ω : Fin T → Fin N => regret V η (tapeLoss f α ω) x₁ p u T
  let B := (∑ t ∈ range T, (α t * G)^2 / (∑ i ∈ range (t+1), α i * μ)) / 2
  have hpw (ω : Fin T → Fin N) : r ω ≤ B :=
    weighted_regret V f hs μ hm hc G hb α ha ω p hp x₁ hx u hu
  have h : (∫ ω, r ω ∂P) ≤ B := by
    simpa using (integral_mono (μ := P) (f := r) (g := fun _ => B)
      Integrable.of_finite (integrable_const _) hpw)
  exact (projected_conversion V f hs hf ht α ha η x₁ hx p u hu).trans
    (div_le_div_of_nonneg_right h (sum_nonneg fun i hi => (ha i (mem_range.mp hi)).le))

end BanditRL.OnlineTraining

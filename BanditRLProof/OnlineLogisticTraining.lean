import BanditRLProof.OnlineLogisticMinimum

/-!
Francesco Orabona, arXiv 1912.13213v10, printed p. 26, PDF p. 38.
Use an arbitrary comparator and the attained minimum of the penalized objective to prove Example 3.5.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)

noncomputable section
namespace BanditRL.OnlineTraining

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [fd : FiniteDimensional ℝ E]

theorem training_rate [MeasurableSpace E] [BorelSpace E]
    {N T : ℕ} [NeZero N] (hT : 0 < T) (f : E → Fin N → ℝ)
    (hf : Measurable (fun r : E × Fin N => f r.1 r.2))
    (hs : ∀ i, SubdifferentiableOn fullSpace (fun x => (f x i : EReal)))
    (R : ℝ) (hR : 0 < R)
    (hb : ∀ i x b, b ∈ SourceSubdifferential (fun v => (f v i : EReal)) x → ‖b‖ ≤ R)
    (p : SupportPolicy (E := E))
    (hp : ∀ ω : Fin T → Fin N, LegalFeedback fullSpace (fun _ => 1 / (R * Real.sqrt (T : ℝ)))
      (tapeLoss f (fun _ => 1) ω) 0 p T) (u : E) :
    trainingGap f (fun _ => 1) (fun _ => 1) (1 / (R * Real.sqrt (T : ℝ))) p T u ≤
      R * (‖u‖ ^ 2 + 1) / (2 * Real.sqrt (T : ℝ)) := by
  have tpos : (0 : ℝ) < T := by exact_mod_cast hT
  have spos : 0 < Real.sqrt (T : ℝ) := by positivity
  refine (training_bound hT f hf hs R hb (fun _ => 1) (fun _ _ => zero_lt_one)
    (1 / (R * Real.sqrt (T : ℝ))) (by positivity) p hp u).trans ?_
  simp only [one_mul, sum_const, card_range, nsmul_eq_mul, mul_one]
  apply le_of_eq
  field_simp
  ring_nf
  rw [Real.sq_sqrt tpos.le]

theorem example_3_5 [MeasurableSpace E] [BorelSpace E]
    {N T : ℕ} [NeZero N] (hT : 0 < T) (z : Fin N → E) (y : Fin N → ℝ)
    (hy : ∀ i, y i = -1 ∨ y i = 1) (R : ℝ) (hz : ∀ i, ‖z i‖ ≤ R) (hR : 0 < R)
    (p : SupportPolicy (E := E))
    (hp : ∀ ω : Fin T → Fin N, LegalFeedback fullSpace (fun _ => 1 / (R * Real.sqrt (T : ℝ)))
      (tapeLoss (logisticLoss z y) (fun _ => 1) ω) 0 p T) :
    let c := R / (2 * Real.sqrt (T : ℝ))
    let G := fun u : E => empirical (logisticLoss z y) u + c * ‖u‖ ^ 2
    ∃ v : E, (∀ u : E, G v ≤ G u) ∧
      (∫ ω : Fin T → Fin N, empirical (logisticLoss z y) ((range T).centerMass (fun _ => (1 : ℝ))
        (output fullSpace (fun _ => 1 / (R * Real.sqrt (T : ℝ)))
          (tapeLoss (logisticLoss z y) (fun _ => 1) ω) 0 p))
        ∂Measure.pi (fun _ : Fin T => (PMF.uniformOfFintype (Fin N)).toMeasure)) ≤ c + G v := by
  intro c G
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨hf, hcont, hm, hs, hb⟩ := logistic_data z y hy R hz
  obtain ⟨v, hv⟩ := quadratic_minimum _ hcont (fun x => (hf x).le) c hc
  refine ⟨v, hv, ?_⟩
  have h := training_rate hT _ hm hs R hR hb p hp v
  unfold trainingGap at h
  refine (sub_le_iff_le_add.mp h).trans_eq ?_
  unfold G c
  ring

end BanditRL.OnlineTraining

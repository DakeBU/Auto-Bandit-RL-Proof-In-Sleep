import BanditRLProof.OnlineLogisticComparator
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 3.1, Example 3.5 and Problem 3.1, pp. 24–26 and 33.
The risk at the uniform average of the played decisions, on the product law of independent uniform draws. The canonical subgradient policy is legal. Every output has risk at least the infimum.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy

noncomputable section
namespace BanditRL.OnlineTraining

def trainedLogisticRisk {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {N : ℕ} [NeZero N] (z : Fin N → E) (y : Fin N → ℝ) (R : ℝ)
    (p : SupportPolicy (E := E)) (T : ℕ) : ℝ :=
  ∫ ω : Fin T → Fin N, empirical (logisticLoss z y) ((range T).centerMass (fun _ => (1 : ℝ))
    (output fullSpace (fun _ => 1 / (R * Real.sqrt (T : ℝ)))
      (tapeLoss (logisticLoss z y) (fun _ => 1) ω) 0 p))
    ∂Measure.pi (fun _ : Fin T => (PMF.uniformOfFintype (Fin N)).toMeasure)

theorem logistic_feedback {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {N : ℕ} [NeZero N] (z : Fin N → E) (y : Fin N → ℝ)
    (η : ℕ → ℝ) (T : ℕ) :
    ∀ ω : Fin T → Fin N, LegalFeedback fullSpace η
      (tapeLoss (logisticLoss z y) (fun _ => 1) ω) 0 canonicalPolicy T := by
  intro ω
  apply oracle_feedback _ _ _ _ _ (Set.mem_univ _) _ (canonicalPolicy_legal _)
  intro t ht
  let i := ω ⟨t,ht⟩
  have e : tapeLoss (logisticLoss z y) (fun _ => 1) ω t =
      fun x => (logisticLoss z y x i : EReal) := by
    funext x
    simp [tapeLoss, ht, i]
  rw [e]
  exact ⟨⟨fun _ => EReal.coe_ne_bot _,0,logisticLoss z y 0 i,rfl⟩,
    fun x _ => ⟨_,(logistic_support z y x i).1⟩⟩

theorem risk_infimum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {N : ℕ} [NeZero N] (z : Fin N → E) (y : Fin N → ℝ) (R : ℝ)
    (p : SupportPolicy (E := E)) (T : ℕ) :
    sInf (Set.range (empirical (logisticLoss z y))) ≤ trainedLogisticRisk z y R p T := by
  let F := empirical (logisticLoss z y)
  have h : BddBelow (Set.range F) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x,rfl⟩
    exact div_nonneg (sum_nonneg (fun i _ =>
      Real.log_nonneg (le_add_of_nonneg_right (Real.exp_pos _).le))) (Nat.cast_nonneg _)
  let μ := Measure.pi (fun _ : Fin T => (PMF.uniformOfFintype (Fin N)).toMeasure)
  haveI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have e : sInf (Set.range F) = ∫ _ : Fin T → Fin N, sInf (Set.range F) ∂μ := by simp
  refine e.le.trans (integral_mono (integrable_const _) Integrable.of_finite ?_)
  exact fun ω => csInf_le h (Set.mem_range_self _)

end BanditRL.OnlineTraining

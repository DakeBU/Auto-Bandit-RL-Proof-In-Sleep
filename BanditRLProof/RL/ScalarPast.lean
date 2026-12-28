import BanditRLProof.RL.ScalarRisk
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 5, auxiliary analysis for Theorem 5.5, pp. 67–68.
Show that the balance and the action are measurable before each reward, then center prediction errors with a signed multiplier.
-/

open MeasureTheory Filter Topology
open scoped ProbabilityTheory
noncomputable section
namespace BanditRLProof.RL.FixedPrior

theorem balance_past {Ω : Type*} (G : MeasurableSpace Ω)
    (b : ℝ) (r : ℕ → Ω → ℝ) (i : ℕ) (hp : ∀ t < i, Measurable[G] (r t)) :
    Measurable[G] (beforeSum b r i) := by
  letI : MeasurableSpace Ω := G
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    have hi := ih fun t ht => hp t (Nat.lt_succ_of_lt ht)
    have hri := hp i (Nat.lt_succ_self i)
    change Measurable (fun ω => stoppedAdd b (beforeSum b r i ω) (r i ω))
    exact Measurable.ite (measurableSet_lt hi.abs measurable_const) (hi.add hri) hi

theorem action_past {Ω : Type*} (G : MeasurableSpace Ω)
    (a l h b : ℝ) (r : ℕ → Ω → ℝ) (i : ℕ) (hp : ∀ t < i, Measurable[G] (r t)) :
    Measurable[G] (fun ω => scalarAction a l h b (beforeSum b r i ω)) := by
  exact (choice_measurable a l h b).comp (balance_past G b r i hp)

theorem residual_multiplier {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    (Z Y W : Ω → ℝ) (hi : Integrable Z μ) (hw : Measurable[G] W)
    (hb : ∃ K : ℝ, ∀ ω, |W ω| ≤ K) (hc : μ[Z | G] =ᵐ[μ] Y) :
    Integrable (fun ω => W ω*(Z ω-Y ω)) μ ∧
      (∫ ω, W ω*(Z ω-Y ω) ∂μ) = 0 := by
  obtain ⟨K,hK⟩ := hb
  have hw' : Measurable[mΩ] W := hw.mono hG le_rfl
  have hbd : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ K :=
    Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hK ω
  have hy : Integrable Y μ := integrable_condExp.congr hc
  have h₁ : Integrable (W*Z) μ := hi.bdd_mul hw'.aestronglyMeasurable hbd
  have h₂ : Integrable (W*Y) μ := hy.bdd_mul hw'.aestronglyMeasurable hbd
  have hm := condExp_mul_of_stronglyMeasurable_left hw.stronglyMeasurable h₁ hi
  refine ⟨(hi.sub hy).bdd_mul hw'.aestronglyMeasurable hbd,?_⟩
  simp_rw [mul_sub]
  change (∫ ω, (W*Z) ω - (W*Y) ω ∂μ) = 0
  rw [integral_sub h₁ h₂, sub_eq_zero]
  rw [← integral_condExp hG]
  apply integral_congr_ae
  filter_upwards [hm,hc] with ω hmul he
  simp only [hmul,Pi.mul_apply,he]

theorem history_test {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    (m a l h b : ℝ) (r : ℕ → Ω → ℝ) (i : ℕ)
    (hp : ∀ t < i, Measurable[G] (r t)) (hi : Integrable (r i) μ)
    (hc : μ[r i | G] =ᵐ[μ] fun ω => m*scalarAction a l h b (beforeSum b r i ω)) :
    @observedMean Ω mΩ μ m a l h b (beforeSum b r i) (r i) := by
  intro f hf bf
  refine residual_multiplier (mΩ := mΩ) μ hG (r i) _ (fun ω => f (beforeSum b r i ω))
    hi (hf.comp (balance_past G b r i hp)) ?_ hc
  obtain ⟨K,hK⟩ := bf
  exact ⟨K,fun ω => hK _⟩

end BanditRLProof.RL.FixedPrior

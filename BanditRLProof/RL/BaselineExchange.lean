import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 112-115.
Separate sufficient condition for Lemma 9.6. Conditional centering treats one term. Summable expected norms permit exchange for the infinite series.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem centered_product {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (t : ℕ) (b : Ω → ℝ) (s : Ω → E)
    (hb : StronglyMeasurable[F t] b) (hs : Integrable s μ)
    (hz : μ[s | F t] =ᵐ[μ] (fun _ => 0)) (hi : Integrable (fun ω => b ω • s ω) μ) :
    μ[(fun ω => b ω • s ω) | F t] =ᵐ[μ] (fun _ => 0) ∧
    (∫ ω, b ω • s ω ∂μ) = 0 := by
  have hc := condExp_smul_of_aestronglyMeasurable_left (μ := μ)
    (g := s) hb.aestronglyMeasurable hi hs
  have he : μ[(fun ω => b ω • s ω) | F t] =ᵐ[μ] fun _ => 0 := by
    refine hc.trans ?_
    filter_upwards [hz] with ω h
    change b ω • (μ[s | F t] ω) = (0 : E)
    rw [h, smul_zero]
  refine ⟨he, ?_⟩
  rw [← integral_condExp (F.le t), integral_congr_ae he]
  simp

theorem absolute_exchange {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : ℕ → Ω → E) (hi : ∀ t, Integrable (v t) μ)
    (ha : Summable (fun t => ∫ ω, ‖v t ω‖ ∂μ))
    (hz : ∀ t, (∫ ω, v t ω ∂μ) = 0) :
    (∀ᵐ ω ∂μ, Summable (fun t => ‖v t ω‖)) ∧
    Integrable (fun ω => ∑' t, v t ω) μ ∧ (∫ ω, ∑' t, v t ω ∂μ) = 0 := by
  have hm (n : ℕ) : AEMeasurable (fun ω => ‖v n ω‖ₑ) μ := (hi n).1.enorm
  have ht : (∫⁻ ω, ∑' n, ‖v n ω‖ₑ ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hm]
    have hx (n : ℕ) := ofReal_integral_norm_eq_lintegral_enorm (hi n)
    have hn (i : ℕ) : 0 ≤ ∫ ω, ‖v i ω‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
    simp_rw [← hx]
    rw [← ENNReal.ofReal_tsum_of_nonneg hn ha]
    exact ENNReal.ofReal_ne_top
  have hsum : ∀ᵐ ω ∂μ, Summable (fun t => ‖v t ω‖) := by
    filter_upwards [ae_lt_top' (AEMeasurable.ennreal_tsum hm) ht] with ω hw
    change Summable (fun t => (‖v t ω‖₊ : ℝ))
    rw [← ENNReal.tsum_coe_ne_top_iff_summable_coe]
    exact hw.ne
  refine ⟨hsum, ⟨?_, ?_⟩, ?_⟩
  · apply aestronglyMeasurable_of_tendsto_ae (f := fun n ω => ∑ t ∈ range n, v t ω) atTop
    · exact fun n => (range n).aestronglyMeasurable_fun_sum fun i _ => (hi i).1
    · exact hsum.mono fun _ hω => hω.of_norm.hasSum.tendsto_sum_nat
  · exact lt_of_le_of_lt (lintegral_mono fun _ => enorm_tsum_le_tsum_enorm) ht.lt_top
  · rw [← integral_tsum_of_summable_integral_norm hi ha]
    simp_rw [hz]
    exact tsum_zero

end BanditRLProof.PolicyGradient

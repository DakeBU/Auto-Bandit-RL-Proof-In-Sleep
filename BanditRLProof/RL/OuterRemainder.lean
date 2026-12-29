import BanditRLProof.RL.ObservableWeight

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 112–114.
Quantify the tail of a discounted vector series and its integrated partial sums. No individual reward path is cut short.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace BanditRLProof.PolicyGradient

theorem outer_remainder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (γ B : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1) (hB : 0 ≤ B)
    (v : ℕ → E) (hv : ∀ n, ‖v n‖ ≤ B) :
    Summable (fun n => ‖γ ^ n • v n‖) ∧
      ∀ T : ℕ, ‖(∑' n, γ ^ n • v n) - ∑ n ∈ range T, γ ^ n • v n‖ ≤ γ ^ T * B / (1 - γ) := by
  have b (n : ℕ) : ‖γ ^ n • v n‖ ≤ γ ^ n * B := by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hγ _)]
    exact mul_le_mul_of_nonneg_left (hv n) (pow_nonneg hγ n)
  have hg := summable_geometric_of_lt_one hγ hlt
  have ha : Summable (fun n => ‖γ ^ n • v n‖) :=
    (hg.mul_right B).norm.of_norm_bounded fun n => by
      rw [Real.norm_of_nonneg (norm_nonneg _),
        Real.norm_of_nonneg (mul_nonneg (pow_nonneg hγ n) hB)]
      exact b n
  refine ⟨ha, fun T => ?_⟩
  rw [← ha.of_norm.sum_add_tsum_nat_add T, add_sub_cancel_left]
  have hs : Summable (fun i => ‖γ ^ (i + T) • v (i + T)‖) :=
    ha.comp_injective (add_left_injective T)
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  calc
    _ ≤ ∑' i : ℕ, γ ^ i * (γ ^ T * B) := by
      apply hs.tsum_le_tsum _ (hg.mul_right _)
      intro i
      simpa only [pow_add, mul_assoc] using b (i+T)
    _ = γ ^ T * B / (1 - γ) := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one hγ hlt, div_eq_mul_inv, mul_comm]

theorem discounted_mean {Ω : Type*} [MeasurableSpace Ω]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (γ B : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (hB : 0 ≤ B) (v : ℕ → Ω → E) (hi : ∀ n, Integrable (v n) ν)
    (hv : ∀ n ω, ‖v n ω‖ ≤ B) :
    let Y := fun ω => ∑' n, γ ^ n • v n ω
    Integrable Y ν ∧ HasSum (fun n => γ ^ n • ∫ ω, v n ω ∂ν) (∫ ω, Y ω ∂ν) ∧
      ∀ T : ℕ, ‖(∫ ω, Y ω ∂ν) - ∫ ω, ∑ n ∈ range T, γ ^ n • v n ω ∂ν‖ ≤
        γ ^ T * B / (1 - γ) := by
  intro Y
  let F := fun (n : ℕ) ω => γ ^ n • v n ω
  have iF (n) : Integrable (F n) ν := (hi n).smul (γ ^ n)
  have hω (ω) := outer_remainder γ B hγ hlt hB (fun n => v n ω) (fun n => hv n ω)
  have H : Integrable Y ν := by
    apply Integrable.of_bound (C := B / (1-γ))
    · apply aestronglyMeasurable_of_tendsto_ae
        (f := fun n ω => ∑ i ∈ range n, F i ω) atTop
      · exact fun n => (range n).aestronglyMeasurable_fun_sum fun i _ => (iF i).1
      · exact Eventually.of_forall fun ω => (hω ω).1.of_norm.hasSum.tendsto_sum_nat
    · exact Eventually.of_forall fun ω => by simpa using (hω ω).2 0
  have ha : Summable (fun n => ∫ ω, ‖F n ω‖ ∂ν) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun ω => norm_nonneg _) ?_
      ((summable_geometric_of_lt_one hγ hlt).mul_right B)
    intro n
    have b : (∫ ω, ‖F n ω‖ ∂ν) ≤ ∫ _ : Ω, γ ^ n * B ∂ν := by
      apply integral_mono (iF n).norm (integrable_const _)
      intro ω
      simp only [F, norm_smul, Real.norm_of_nonneg (pow_nonneg hγ _)]
      exact mul_le_mul_of_nonneg_left (hv n ω) (pow_nonneg hγ n)
    simpa using b
  refine ⟨H, (hasSum_integral_of_summable_integral_norm iF ha).congr_fun ?_, ?_⟩
  · exact fun n => (integral_smul (γ ^ n) (v n)).symm
  intro T
  have iT : Integrable (fun ω => ∑ n ∈ range T, F n ω) ν :=
    integrable_finset_sum _ fun n _ => iF n
  rw [← integral_sub H iT]
  simpa using norm_integral_le_of_norm_le_const (μ := ν)
    (f := fun ω => Y ω - ∑ n ∈ range T, F n ω)
    (C := γ ^ T * B / (1-γ)) (Eventually.of_forall fun ω => (hω ω).2 T)

end BanditRLProof.PolicyGradient

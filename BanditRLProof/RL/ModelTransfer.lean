import BanditRLProof.RL.FiniteStationary
import BanditRLProof.RL.PlanningImprovement

/-!
Agarwal et al., June 27, 2026.
Lemmas 2.2 and 2.3 and the deterministic implications of Proposition 2.1, pp. 22–23.
-/

open Matrix MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace BanditRLProof.DiscountedRL

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [DecidableEq S] [DecidableEq A]
    (P H : Kernel (S × A) S) [IsMarkovKernel P] [IsMarkovKernel H]
    (r : S × A → ℝ) (γ : ℝ)

/-- Difference of the two expectations of the same state value at a fixed pair. -/
def rowShift (v : S → ℝ) (x : S × A) :=
  (∫ s, v s ∂P x) - ∫ s, v s ∂H x
end

section
/-- Lemma 2.3 for every finite stochastic matrix and every signed vector. -/
theorem resolvent_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hm : M ∈ rowStochastic ℝ ι) {γ : ℝ}
    (hγ : 0 ≤ γ) (hlt : γ < 1) (v : ι → ℝ) :
    ‖(1 - γ • M)⁻¹ *ᵥ v‖ ≤ (1-γ)⁻¹ * ‖v‖ := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_discounted_residual hm hγ hlt)
  have he := discounted_residual_lower hm hγ ((1 - γ • M)⁻¹ *ᵥ v)
  rw [mulVec_mulVec,mul_nonsing_inv _ hu,one_mulVec] at he
  exact (le_inv_mul_iff₀ (sub_pos.mpr hlt)).mpr he

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [DecidableEq S] [DecidableEq A]
    (P H : Kernel (S × A) S) [IsMarkovKernel P] [IsMarkovKernel H]
    (r : S × A → ℝ) (γ : ℝ)

/-- Lemma 2.2. Use the second model for propagation and the first model for continuation. -/
theorem simulation (π : Kernel S A) [IsMarkovKernel π] (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (hγ : 0 ≤ γ) (hlt : γ < 1) :
    actionValue P π r γ - actionValue H π r γ =
      γ • ((1 - γ • policyMatrix H π)⁻¹ *ᵥ rowShift P H (stateValue P π r γ)) := by
  rw [← mulVec_smul]
  apply (fixedPoint_iff_resolvent (policyMatrix_stochastic H π) hγ hlt _ _).mp
  have hp := stationary_consistency P π hr hγ hlt
  have hh := stationary_consistency H π hr hγ hlt
  rw [mulVec_sub]
  funext x
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,policyMatrix_action,rowShift]
  rw [hp.2 x,hh.2 x]
  simp only [hp.1,hh.1]
  ring
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [Nonempty A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P H : Kernel (S × A) S) [IsMarkovKernel P] [IsMarkovKernel H]
    (r : S × A → ℝ) (γ ε : ℝ)

def closeRows (δ : ℝ) : Prop :=
  ∀ x, ∑ s, |(P x).real {s} - (H x).real {s}| ≤ δ
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P H : Kernel (S × A) S) [IsMarkovKernel P] [IsMarkovKernel H]
    (r : S × A → ℝ) {γ ε : ℝ}

omit [MeasurableSingletonClass A] in
/-- Estimate a one-step model discrepancy by the full row distance. -/
theorem shift_bound {δ B : ℝ} (hd : 0 ≤ δ) (hb : 0 ≤ B)
    (h : closeRows P H δ) (v : S → ℝ) (hv : ∀ s, |v s| ≤ B) :
    ‖rowShift P H v‖ ≤ δ * B := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hd hb)).2
  intro x
  rw [rowShift,integral_fintype (table_integrable v (P x)),
    integral_fintype (table_integrable v (H x)),← sum_sub_distrib]
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h x) hb)
  rw [sum_mul]
  apply sum_le_sum
  intro s _
  rw [smul_eq_mul,smul_eq_mul,← sub_mul,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hv s) (abs_nonneg _)

/-- Use one discount factor in the value bound and another in the inverse bound. -/
theorem uniform_value (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (he : 0 ≤ ε) (h : closeRows P H ((1-γ)^2 * ε))
    (π : Kernel S A) [IsMarkovKernel π] :
    ‖actionValue P π r γ - actionValue H π r γ‖ ≤ ε := by
  classical
  have hd := sub_pos.mpr hlt
  have hv (s : S) : |stateValue P π r γ s| ≤ (1-γ)⁻¹ := by
    rw [(stationary_consistency P π hr hγ hlt).1 s,← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const (μ := π s)
      (f := fun a => actionValue P π r γ (s,a)) (C := (1-γ)⁻¹)
      (Filter.Eventually.of_forall fun a => by
        have ha := actionValue_bounds P π hr hγ hlt (s,a)
        rw [Real.norm_of_nonneg ha.1]
        exact ha.2)
  have hs := shift_bound P H (mul_nonneg (sq_nonneg _) he) (inv_nonneg.mpr hd.le) h _ hv
  rw [simulation P H r γ π hr hγ hlt,norm_smul,Real.norm_of_nonneg hγ]
  refine le_trans (mul_le_mul_of_nonneg_left
    (resolvent_bound (policyMatrix_stochastic H π) hγ hlt _) hγ) ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hd.le)) hγ) ?_
  have eq : (1-γ)⁻¹ * ((1-γ)^2 * ε * (1-γ)⁻¹) = ε := by
    field_simp
  rw [eq]
  exact mul_le_of_le_one_left he hlt.le
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [Nonempty A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P H : Kernel (S × A) S) [IsMarkovKernel P] [IsMarkovKernel H]
    (r : S × A → ℝ) (γ ε : ℝ)

/-- Compare the two stationary maximizers that attain the history-policy suprema. -/
theorem optimal_transfer (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (he : 0 ≤ ε)
    (hu : ∀ f : S → A, ‖evalQ P r γ f - evalQ H r γ f‖ ≤ ε) :
    ‖topQ H r γ - topQ P r γ‖ ≤ ε := by
  obtain ⟨v,q,f,c⟩ := candidate_exists P hr hγ hlt
  obtain ⟨w,u,g,d⟩ := candidate_exists H hr hγ hlt
  have hp (x : S × A) : topQ P r γ x = evalQ P r γ f x := by
    rw [(c.identify hr hγ hlt).1]
    exact (c.stationary_action hr hγ hlt x).symm
  have hh (x : S × A) : topQ H r γ x = evalQ H r γ g x := by
    rw [(d.identify hr hγ hlt).1]
    exact (d.stationary_action hr hγ hlt x).symm
  apply (pi_norm_le_iff_of_nonneg he).2
  intro x
  rw [Pi.sub_apply,Real.norm_eq_abs,abs_le]
  have h (a : S → A) := (pi_norm_le_iff_of_nonneg he).mp (hu a) x
  simp only [Pi.sub_apply,Real.norm_eq_abs,abs_le] at h
  constructor
  · linarith only [(h f).2,hp x,(policy_gap H hr hγ hlt f x).1]
  · linarith only [(h g).1,hh x,(policy_gap P hr hγ hlt g x).1]

/-- The deterministic part of Proposition 2.1. The last implication concerns action values only. -/
theorem transfer_results :
  (∀ x, r x ∈ Set.Icc 0 1) → 0 ≤ γ → γ < 1 → 0 ≤ ε →
    closeRows P H ((1-γ)^2 * ε) →
    (∀ (π : Kernel S A) [IsMarkovKernel π],
      ‖actionValue P π r γ - actionValue H π r γ‖ ≤ ε) ∧
    ‖topQ H r γ - topQ P r γ‖ ≤ ε ∧
    ∀ (π : Kernel S A) [IsMarkovKernel π], actionValue H π r γ = topQ H r γ →
      ‖actionValue P π r γ - topQ P r γ‖ ≤ 2 * ε := by
  intro hr hγ hlt he h
  have hu := uniform_value P H r hr hγ hlt he h
  have ho := optimal_transfer P H r γ ε hr hγ hlt he
    (fun f => hu (Kernel.deterministic f (measurable_of_countable f)))
  refine ⟨hu,ho,?_⟩
  intro π _ hπ
  have hp := hu π
  rw [hπ] at hp
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (topQ H r γ) _).trans (add_le_add hp ho)
end

end BanditRLProof.DiscountedRL

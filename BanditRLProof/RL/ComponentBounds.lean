import BanditRLProof.RL.ModelTransfer

/-!
Agarwal et al., June 27, 2026.
Lemma 2.5, p. 25. The two sides follow different optimal actions in the same second model.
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

/-- Propagate a single signed vector through the second model under a specified selector. -/
def propagatedShift (v : S → ℝ) (f : S → A) :=
  γ • ((1 - γ • policyMatrix H (Kernel.deterministic f (measurable_of_countable f)))⁻¹ *ᵥ
    rowShift P H v)
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [DecidableEq S] [DecidableEq A]
    (P H : Kernel (S × A) S) [IsMarkovKernel P] [IsMarkovKernel H]
    {r : S × A → ℝ} {γ : ℝ}

omit [DecidableEq S] [DecidableEq A] in
/-- State optimality implies optimality after every forced initial action. -/
theorem optimal_pair [Nonempty A] (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (f : S → A)
    (hf : stateValue P (Kernel.deterministic f (measurable_of_countable f)) r γ = topV P r γ) :
    evalQ P r γ f = topQ P r γ := by
  obtain ⟨v,q,a,c⟩ := candidate_exists P hr hγ hlt
  obtain ⟨hq,hv,_⟩ := c.identify hr hγ hlt
  funext x
  unfold evalQ
  rw [(stationary_consistency P _ hr hγ hlt).2 x,hf,hv,hq,c.update]

omit [IsMarkovKernel P] in
/-- Expand the discounted propagation by one step. -/
theorem shift_step (hγ : 0 ≤ γ) (hlt : γ < 1) (v : S → ℝ) (f : S → A) (x : S × A) :
    propagatedShift P H γ v f x = γ * rowShift P H v x +
      γ * ∫ s, propagatedShift P H γ v f (s,f s) ∂H x := by
  let π := Kernel.deterministic f (measurable_of_countable f)
  have h := (fixedPoint_iff_resolvent (policyMatrix_stochastic H π) hγ hlt
    (γ • rowShift P H v) (propagatedShift P H γ v f)).mpr (by rw [mulVec_smul]; rfl)
  have e := congrFun h x
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,policyMatrix_action,π,
    Kernel.deterministic_apply,integral_dirac] at e
  exact e
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [DecidableEq S] [DecidableEq A]
    (P H : Kernel (S × A) S) [IsMarkovKernel P] [IsMarkovKernel H]
    {r : S × A → ℝ} {γ : ℝ}

/-- Lemma 2.5. The true optimizer supplies the upper bound and the second optimizer supplies the lower bound. -/
theorem component_bounds (r : S × A → ℝ) (γ : ℝ) :
  Nonempty A → (∀ x, r x ∈ Set.Icc 0 1) → 0 ≤ γ → γ < 1 →
  ∀ f g : S → A,
    stateValue P (Kernel.deterministic f (measurable_of_countable f)) r γ = topV P r γ →
    stateValue H (Kernel.deterministic g (measurable_of_countable g)) r γ = topV H r γ →
    topQ P r γ - topQ H r γ ≤ propagatedShift P H γ (topV P r γ) f ∧
    propagatedShift P H γ (topV P r γ) g ≤ topQ P r γ - topQ H r γ := by
  intro ha hr hγ hlt f g hf hg
  letI : Nonempty A := ha
  constructor
  · have h := simulation P H r γ (Kernel.deterministic f (measurable_of_countable f)) hr hγ hlt
    rw [hf] at h
    change evalQ P r γ f - evalQ H r γ f = propagatedShift P H γ (topV P r γ) f at h
    rw [optimal_pair P hr hγ hlt f hf] at h
    rw [← h]
    intro x
    exact sub_le_sub_left (sub_nonneg.mp (policy_gap H hr hγ hlt f x).1) _
  · refine policy_order H (r := γ • rowShift P H (topV P r γ)) hγ hlt g _ _
      (fun x => (shift_step P H hγ hlt _ g x).le) ?_
    intro x
    obtain ⟨v,q,a,c⟩ := candidate_exists P hr hγ hlt
    obtain ⟨hq,hv,_⟩ := c.identify hr hγ hlt
    have h := fixed_policy_step H hr hγ hlt g x
    rw [optimal_pair H hr hγ hlt g hg] at h
    simp only [hq,hv,Pi.smul_apply,smul_eq_mul,rowShift,Pi.sub_apply]
    rw [integral_sub (table_integrable (fun s => q (s,g s)) (H x))
      (table_integrable (fun s => topQ H r γ (s,g s)) (H x))]
    have e := integral_mono (table_integrable (fun s => q (s,g s)) (H x))
      (table_integrable v (H x)) (fun s => c.upper s (g s))
    linarith only [h,c.update x,mul_le_mul_of_nonneg_left e hγ]
end

end BanditRLProof.DiscountedRL

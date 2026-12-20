import BanditRLProof.RL.DiscountedOptimality

/-!
Agarwal et al., June 27, 2026, Section 1.3.1. The Bellman update on finite tables.
The action maximum and a probability row each preserve a uniform error bound.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace BanditRLProof.DiscountedRL

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (P : Kernel (S × A) S) (r : S × A → ℝ) (γ : ℝ)

def backup (q : S × A → ℝ) (x : S × A) : ℝ :=
  r x + γ * ∫ s, maxValue q s ∂P x

def sweep : ℕ → S × A → ℝ
  | 0 => 0
  | k+1 => backup P r γ (sweep k)

def greedyFor (q : S × A → ℝ) (f : S → A) : Prop :=
  ∀ s a, q (s,a) ≤ q (s,f s)

end BanditRLProof.DiscountedRL

open MeasureTheory ProbabilityTheory
noncomputable section
namespace BanditRLProof.DiscountedRL
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]

omit [Fintype S] in
theorem greedy_exists (q : S × A → ℝ) : ∃ f, greedyFor q f := by
  have h (s : S) : ∃ a, ∀ b, q (s,b) ≤ q (s,a) := by
    obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (fun a => q (s,a)) Finset.univ_nonempty
    exact ⟨a,fun b => ha b (Finset.mem_univ _)⟩
  choose f hf using h
  exact ⟨f,hf⟩

theorem max_gap (q u : S × A → ℝ) (s : S) :
    |maxValue q s - maxValue u s| ≤ ‖q-u‖ := by
  have aux (a b : S × A → ℝ) : maxValue a s - maxValue b s ≤ ‖a-b‖ := by
    apply sub_le_iff_le_add.mpr
    apply ciSup_le
    intro i
    have hi : b (s,i) ≤ maxValue b s :=
      le_ciSup (Set.finite_range (fun j => b (s,j))).bddAbove i
    have h := norm_le_pi_norm (a-b) (s,i)
    rw [Pi.sub_apply, Real.norm_eq_abs] at h
    linarith [(abs_le.mp h).2]
  exact abs_sub_le_iff.mpr ⟨aux q u,by rw [norm_sub_rev]; exact aux u q⟩

variable [MeasurableSpace S] [MeasurableSingletonClass S]

theorem table_integrable {X : Type*} [MeasurableSpace X] [Fintype X]
    [MeasurableSingletonClass X] (q : X → ℝ) (μ : Measure X) [IsProbabilityMeasure μ] :
    Integrable q μ :=
  Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable ‖q‖
    (Filter.Eventually.of_forall (norm_le_pi_norm q))

theorem row_gap (μ : Measure S) [IsProbabilityMeasure μ] (v w : S → ℝ) {C : ℝ}
    (h : ∀ s, |v s - w s| ≤ C) :
    |(∫ s, v s ∂μ) - ∫ s, w s ∂μ| ≤ C := by
  rw [← integral_sub (table_integrable v μ) (table_integrable w μ),← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := fun s => v s - w s)
    (C := C) (Filter.Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact h s)

variable [MeasurableSpace A] (P : Kernel (S × A) S) [IsMarkovKernel P]
    (r : S × A → ℝ) {γ : ℝ}

theorem backup_contraction (hγ : 0 ≤ γ) (q u : S × A → ℝ) :
    ‖backup P r γ q - backup P r γ u‖ ≤ γ * ‖q-u‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hγ (norm_nonneg _))).mpr
  intro x
  rw [Pi.sub_apply,backup,backup,add_sub_add_left_eq_sub,← mul_sub,Real.norm_eq_abs,
    abs_mul,abs_of_nonneg hγ]
  exact mul_le_mul_of_nonneg_left (row_gap (P x) _ _ (max_gap q u)) hγ

theorem discount_power {γ : ℝ} (hγ : 0 ≤ γ) (k : ℕ) :
    γ^k ≤ (Real.exp ((k:ℝ)*(1-γ)))⁻¹ := by
  rw [← Real.exp_neg,← mul_neg,Real.exp_nat_mul]
  exact pow_le_pow_left₀ hγ (by linarith [Real.add_one_le_exp (-(1-γ))]) k

end BanditRLProof.DiscountedRL

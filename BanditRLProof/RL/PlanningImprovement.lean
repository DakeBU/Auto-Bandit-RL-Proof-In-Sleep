import BanditRLProof.RL.PlanningValue

/-!
Agarwal et al., Section 1.3.2, Lemma 1.13 and Theorem 1.14.
Exact stationary evaluation followed by a greedy choice. Values contract even
when different tie choices revisit an optimal policy.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace BanditRLProof.DiscountedRL
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (r : S × A → ℝ) (γ : ℝ)

def evalQ (f : S → A) : S × A → ℝ :=
  actionValue P (Kernel.deterministic f (measurable_of_countable f)) r γ

def improves (p : ℕ → S → A) : Prop :=
  ∀ k, greedyFor (evalQ P r γ (p k)) (p (k+1))

end BanditRLProof.DiscountedRL

open MeasureTheory ProbabilityTheory
noncomputable section
namespace BanditRLProof.DiscountedRL
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] {r : S × A → ℝ} {γ : ℝ}

omit [MeasurableSingletonClass A] in
theorem policy_sequence [Nonempty A] (r : S × A → ℝ) (γ : ℝ) (f : S → A) :
    ∃ p, p 0 = f ∧ improves P r γ p := by
  choose G hG using fun q : S × A → ℝ => greedy_exists q
  let p : ℕ → S → A := Nat.rec f (fun _ a => G (evalQ P r γ a))
  exact ⟨p,rfl,fun k => hG (evalQ P r γ (p k))⟩

theorem fixed_policy_step (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (f : S → A) (x : S × A) :
    evalQ P r γ f x = r x + γ * ∫ s, evalQ P r γ f (s,f s) ∂P x := by
  let π := Kernel.deterministic f (measurable_of_countable f)
  refine ((stationary_consistency P π hr hγ hlt).2 x).trans ?_
  have h : stateValue P π r γ = fun s => evalQ P r γ f (s,f s) :=
    funext (deterministic_consistency P f hr hγ hlt)
  rw [h]

theorem policy_order (hγ : 0 ≤ γ) (hlt : γ < 1) (f : S → A)
    (q u : S × A → ℝ)
    (h : ∀ x, q x ≤ r x + γ * ∫ s, q (s,f s) ∂P x)
    (h' : ∀ x, r x + γ * (∫ s, u (s,f s) ∂P x) ≤ u x) : ∀ x, q x ≤ u x := by
  let π := Kernel.deterministic f (measurable_of_countable f)
  let K := transition P π
  have avg (a : S × A → ℝ) (x) : (∫ y, a y ∂K x) = ∫ s, a (s,f s) ∂P x := by
    have hs (s : S) : (∫ y, a y ∂choose π s) = a (s,f s) := by
      rw [choose_apply, integral_map measurable_prodMk_left.aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
      simp [π,Kernel.deterministic_apply,integral_dirac]
    rw [show K = choose π ∘ₖ P from rfl,
      Kernel.integral_comp (η := choose π) (κ := P) (a := x) (table_integrable a (K x))]
    simp only [hs]
  refine discounted_compare K (r := r) hγ hlt q u (fun _ => table_integrable _ _) (fun _ => table_integrable _ _)
    ‖q-u‖ ?_ (fun x => by rw [avg]; exact h x) (fun x => by rw [avg]; exact h' x)
  intro x
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (q-u) x)

theorem improvement_sandwich [Nonempty A] (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (f g : S → A) (hg : greedyFor (evalQ P r γ f) g) (x : S × A) :
    evalQ P r γ f x ≤ backup P r γ (evalQ P r γ f) x ∧
    backup P r γ (evalQ P r γ f) x ≤ evalQ P r γ g x := by
  let q := evalQ P r γ f
  let u := evalQ P r γ g
  have best (s : S) : maxValue q s = q (s,g s) :=
    le_antisymm (ciSup_le (hg s)) (le_ciSup (Set.finite_range (fun a => q (s,a))).bddAbove _)
  have h (y) : q y ≤ r y + γ * ∫ s, q (s,g s) ∂P y := by
    refine (fixed_policy_step P hr hγ hlt f y).trans_le ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (integral_mono (table_integrable _ _) (table_integrable _ _) (fun s => hg s (f s))) hγ)
  have hu := policy_order P hγ hlt g q u h (fun y => (fixed_policy_step P hr hγ hlt g y).ge)
  change q x ≤ backup P r γ q x ∧ backup P r γ q x ≤ u x
  simp only [backup,best]
  refine ⟨h x,le_trans ?_ (fixed_policy_step P hr hγ hlt g x).ge⟩
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (integral_mono (table_integrable _ _) (table_integrable _ _) (fun s => hu (s,g s))) hγ)

end BanditRLProof.DiscountedRL

open MeasureTheory ProbabilityTheory
noncomputable section
namespace BanditRLProof.DiscountedRL

theorem policy_threshold {γ ε : ℝ} (hγ : 0 ≤ γ) (hlt : γ < 1) (he : 0 < ε)
    (k : ℕ) (hk : Real.log (1 / ((1-γ)*ε)) / (1-γ) ≤ (k:ℝ)) :
    γ^k / (1-γ) ≤ ε := by
  have hd := sub_pos.mpr hlt
  rw [div_le_iff₀ hd,Real.log_le_iff_le_exp (by positivity)] at hk
  have hb := discount_power hγ k
  have h := hb.trans (inv_anti₀ (by positivity) hk)
  rw [one_div,inv_inv,mul_comm] at h
  exact (div_le_iff₀ hd).mpr h

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] {r : S × A → ℝ} {γ : ℝ}

theorem policy_gap (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (f : S → A) (x : S × A) :
    topQ P r γ x - evalQ P r γ f x ∈ Set.Icc 0 ((1-γ)⁻¹) := by
  obtain ⟨v,u,g,c⟩ := candidate_exists P hr hγ hlt
  obtain ⟨hu,_,_⟩ := c.identify hr hγ hlt
  rw [hu]
  have lo : evalQ P r γ f x ≤ u x := by
    refine policy_order P hγ hlt f (evalQ P r γ f) u
      (fun y => (fixed_policy_step P hr hγ hlt f y).le) ?_ x
    intro y
    refine le_trans ?_ (c.update y).le
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (integral_mono (table_integrable _ _) (table_integrable _ _) (fun s => c.upper s (f s))) hγ)
  refine ⟨sub_nonneg.mpr lo, le_trans (sub_le_self _ ?_) ?_⟩
  · exact (actionValue_bounds P (Kernel.deterministic f (measurable_of_countable f)) hr hγ hlt x).1
  · rw [← c.stationary_action hr hγ hlt x]
    exact (actionValue_bounds P _ hr hγ hlt x).2

theorem improvement_contraction (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (hγ : 0 ≤ γ) (hlt : γ < 1) (f g : S → A) (hg : greedyFor (evalQ P r γ f) g) :
    ‖topQ P r γ - evalQ P r γ g‖ ≤ γ * ‖topQ P r γ - evalQ P r γ f‖ := by
  have fixed : backup P r γ (topQ P r γ) = topQ P r γ := by
    obtain ⟨v,u,a,c⟩ := candidate_exists P hr hγ hlt
    obtain ⟨hu,_,hm⟩ := c.identify hr hγ hlt
    rw [hu]
    exact Candidate.fixed_backup P c hm
  have b := backup_contraction P r hγ (topQ P r γ) (evalQ P r γ f)
  rw [fixed] at b
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hγ (norm_nonneg _))).mpr
  intro x
  have h := (norm_le_pi_norm _ x).trans b
  rw [Pi.sub_apply,Real.norm_eq_abs] at h
  rw [Pi.sub_apply,Real.norm_of_nonneg (policy_gap P hr hγ hlt g x).1]
  exact (sub_le_sub_left (improvement_sandwich P hr hγ hlt f g hg x).2 _).trans
    (le_trans (le_abs_self _) h)

theorem improvement_rate (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (hγ : 0 ≤ γ) (hlt : γ < 1) (p : ℕ → S → A) (hp : improves P r γ p) (k : ℕ) :
    ‖topQ P r γ - evalQ P r γ (p k)‖ ≤ γ^k * ‖topQ P r γ - evalQ P r γ (p 0)‖ ∧
    γ^k * ‖topQ P r γ - evalQ P r γ (p 0)‖ ≤ γ^k / (1-γ) ∧
    ∀ ε : ℝ, 0 < ε → Real.log (1 / ((1-γ)*ε)) / (1-γ) ≤ (k:ℝ) →
    ∀ x, topQ P r γ x - ε ≤ evalQ P r γ (p k) x := by
  have geom : ‖topQ P r γ - evalQ P r γ (p k)‖ ≤ γ^k * ‖topQ P r γ - evalQ P r γ (p 0)‖ := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_assoc]
      exact (improvement_contraction P hr hγ hlt _ _ (hp k)).trans
        (mul_le_mul_of_nonneg_left ih hγ)
  have uniform : γ^k * ‖topQ P r γ - evalQ P r γ (p 0)‖ ≤ γ^k / (1-γ) := by
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hγ k)
    apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hlt.le))).mpr
    intro x
    have hx := policy_gap P hr hγ hlt (p 0) x
    rw [Pi.sub_apply,Real.norm_of_nonneg hx.1]
    exact hx.2
  refine ⟨geom,uniform,?_⟩
  intro ε he hk x
  have h := (norm_le_pi_norm _ x).trans (geom.trans (uniform.trans (policy_threshold hγ hlt he k hk)))
  rw [Pi.sub_apply,Real.norm_eq_abs] at h
  exact sub_le_comm.mp (abs_le.mp h).2

end BanditRLProof.DiscountedRL

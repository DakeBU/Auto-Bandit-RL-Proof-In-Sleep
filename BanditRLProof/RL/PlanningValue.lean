import BanditRLProof.RL.PlanningBackup

/-!
Greedy loss and Q-value iteration, Lemma 1.11 and Theorem 1.12.
Any greedy tie choice is allowed. The residual certificate is a derived application.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace BanditRLProof.DiscountedRL
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] {r : S × A → ℝ} {γ : ℝ}

theorem greedy_loss (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (q : S × A → ℝ) (f : S → A) (hf : greedyFor q f) :
    let π := Kernel.deterministic f (measurable_of_countable f)
    ∀ s, topV P r γ s - 2 * ‖q - topQ P r γ‖ / (1-γ) ≤ stateValue P π r γ s := by
  intro π
  obtain ⟨v,u,g,c⟩ := candidate_exists P hr hγ hlt
  obtain ⟨hu,hv,_⟩ := c.identify hr hγ hlt
  rw [hu,hv]
  let w := stateValue P π r γ
  have diff (x : S × A) : |q x - u x| ≤ ‖q-u‖ := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (q-u) x
  have one (s : S) : |v s - u (s,f s)| ≤ 2 * ‖q-u‖ := by
    rw [abs_of_nonneg (sub_nonneg.mpr (c.upper _ _)),← c.best s]
    linarith [(abs_le.mp (diff (s,g s))).1,(abs_le.mp (diff (s,f s))).2,hf s (g s)]
  have h : ‖v-w‖ ≤ 2 * ‖q-u‖ + γ * ‖v-w‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro s
    rw [Pi.sub_apply,Real.norm_eq_abs]
    apply (abs_sub_le (v s) (u (s,f s)) (w s)).trans
    apply add_le_add (one s)
    change |u (s,f s) - stateValue P (Kernel.deterministic f (measurable_of_countable f)) r γ s| ≤ _
    rw [← c.update,deterministic_consistency P f hr hγ hlt,
      (stationary_consistency P π hr hγ hlt).2,add_sub_add_left_eq_sub,
      ← mul_sub,abs_mul,abs_of_nonneg hγ]
    apply mul_le_mul_of_nonneg_left _ hγ
    apply row_gap (P (s,f s)) v w
    intro t
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm (v-w) t
  have hh : ‖v-w‖ ≤ 2 * ‖q-u‖ / (1-γ) := by
    rw [le_div_iff₀ (sub_pos.mpr hlt)]
    linarith
  intro s
  have h' := (norm_le_pi_norm (v-w) s).trans hh
  rw [Pi.sub_apply,Real.norm_eq_abs] at h'
  exact sub_le_comm.mp (abs_le.mp h').2

end BanditRLProof.DiscountedRL

open MeasureTheory ProbabilityTheory
noncomputable section
namespace BanditRLProof.DiscountedRL

theorem sweep_threshold {γ ε : ℝ} (hγ : 0 ≤ γ) (hlt : γ < 1) (he : 0 < ε)
    (k : ℕ) (hk : 1 / (1-γ) * Real.log (2 / ((1-γ)^2 * ε)) ≤ (k:ℝ)) :
    2 * (γ^k * (1-γ)⁻¹) / (1-γ) ≤ ε := by
  have hd := sub_pos.mpr hlt
  have hl : 2 / ((1-γ)^2 * ε) ≤ Real.exp ((k:ℝ)*(1-γ)) := by
    rw [← Real.log_le_iff_le_exp (by positivity)]
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hd] at hk
    exact hk
  have hb := discount_power hγ k
  have h2 := hb.trans ((inv_anti₀ (by positivity) hl))
  rw [inv_div] at h2
  rw [div_le_iff₀ hd,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ hd]
  linarith

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] {r : S × A → ℝ} {γ : ℝ}

omit [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Fintype S] [Fintype A] [Nonempty A] [IsMarkovKernel P] in
theorem Candidate.fixed_backup {v : S → ℝ} {u : S × A → ℝ} {f : S → A}
    (c : Candidate P r γ v u f) (hm : maxValue u = v) : backup P r γ u = u := by
  funext x
  rw [backup,hm]
  exact c.update x

theorem sweep_error (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1) (k : ℕ) :
    ‖sweep P r γ k - topQ P r γ‖ ≤ γ^k * (1-γ)⁻¹ := by
  obtain ⟨v,u,f,c⟩ := candidate_exists P hr hγ hlt
  obtain ⟨hu,_,hm⟩ := c.identify hr hγ hlt
  rw [hu]
  have fixed := Candidate.fixed_backup P c hm
  induction k with
  | zero =>
    rw [sweep,zero_sub,norm_neg,pow_zero,one_mul]
    apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hlt.le))).mpr
    intro x
    rw [← c.stationary_action hr hγ hlt x]
    have hb := actionValue_bounds P (Kernel.deterministic f (measurable_of_countable f)) hr hγ hlt x
    rw [Real.norm_of_nonneg hb.1]
    exact hb.2
  | succ k ih =>
    rw [sweep,pow_succ',mul_assoc]
    have h := backup_contraction P r hγ (sweep P r γ k) u
    rw [fixed] at h
    exact h.trans (mul_le_mul_of_nonneg_left ih hγ)

theorem sweep_guarantee (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (ε : ℝ) (he : 0 < ε) (k : ℕ)
    (hk : 1 / (1-γ) * Real.log (2 / ((1-γ)^2 * ε)) ≤ (k:ℝ))
    (f : S → A) (hf : greedyFor (sweep P r γ k) f) :
    let π := Kernel.deterministic f (measurable_of_countable f)
    ∀ s, topV P r γ s - ε ≤ stateValue P π r γ s := by
  intro π s
  refine le_trans (sub_le_sub_left ?_ _) (greedy_loss P hr hγ hlt _ f hf s)
  refine le_trans ?_ (sweep_threshold hγ hlt he k hk)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sweep_error P hr hγ hlt k) (by norm_num))
    (sub_nonneg.mpr hlt.le)

end BanditRLProof.DiscountedRL

open MeasureTheory ProbabilityTheory
noncomputable section
namespace BanditRLProof.DiscountedRL
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (P : Kernel (S × A) S) (r : S × A → ℝ) (γ : ℝ)
    [IsMarkovKernel P] [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A]

/-- A separate a posteriori certificate. It requires the true Bellman residual. -/
theorem residual_certificate (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (q : S × A → ℝ) (f : S → A) (hf : greedyFor q f) :
    let π := Kernel.deterministic f (measurable_of_countable f)
    ∀ s, topV P r γ s - 2 * ‖q - backup P r γ q‖ / (1-γ) ≤ stateValue P π r γ s := by
  intro π
  obtain ⟨v,u,g,c⟩ := candidate_exists P hr hγ hlt
  obtain ⟨_,hv,hm⟩ := c.identify hr hγ hlt
  let w := stateValue P π r γ
  let m := maxValue q
  let δ := ‖q - backup P r γ q‖
  have fixed := Candidate.fixed_backup P c hm
  have qu : ‖q-u‖ ≤ δ / (1-γ) := by
    have h := backup_contraction P r hγ q u
    rw [fixed] at h
    have tri := dist_triangle q (backup P r γ q) u
    simp only [dist_eq_norm] at tri
    have hi : ‖q-u‖ ≤ δ + γ * ‖q-u‖ := tri.trans (add_le_add le_rfl h)
    rw [le_div_iff₀ (sub_pos.mpr hlt)]
    linarith
  have he (s : S) : m s = q (s,f s) := by
    exact le_antisymm (ciSup_le (hf s))
      (le_ciSup (Set.finite_range (fun a => q (s,a))).bddAbove (f s))
  have mw : ‖m-w‖ ≤ δ / (1-γ) := by
    have dn : 0 ≤ δ := norm_nonneg _
    have hi : ‖m-w‖ ≤ δ + γ * ‖m-w‖ := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      intro s
      rw [Pi.sub_apply,Real.norm_eq_abs,he]
      apply (abs_sub_le _ (backup P r γ q (s,f s)) _).trans
      apply add_le_add
      · simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (q-backup P r γ q) (s,f s)
      · have hw : w s = r (s,f s) + γ * ∫ t, w t ∂P (s,f s) :=
          (deterministic_consistency P f hr hγ hlt s).trans
            ((stationary_consistency P π hr hγ hlt).2 _)
        rw [hw,backup,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_nonneg hγ]
        apply mul_le_mul_of_nonneg_left _ hγ
        apply row_gap _ m w
        intro t
        simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (m-w) t
    rw [le_div_iff₀ (sub_pos.mpr hlt)]
    linarith
  intro s
  rw [hv]
  have a : |m s - v s| ≤ δ / (1-γ) := by
    rw [← hm]
    exact (max_gap q u s).trans qu
  have b := (norm_le_pi_norm (m-w) s).trans mw
  rw [Pi.sub_apply,Real.norm_eq_abs] at b
  change v s - 2 * δ / (1-γ) ≤ w s
  rw [mul_div_assoc]
  linarith [(abs_le.mp a).1,(abs_le.mp b).2]

end BanditRLProof.DiscountedRL

import BanditRLProof.RL.FixedDirectionCheck
import BanditRLProof.RL.FittedDirectionCheck

/-!
Agarwal et al., June 27, 2026, pp. 26–27. Two accuracy ranges, one event and all stationary optimizers.
-/

open MeasureTheory ProbabilityTheory Matrix Finset
noncomputable section
namespace BanditRLProof.DiscountedRL

section
/-- Check the absorption condition and the planning accuracy in the larger tolerance range. -/
theorem discounted_budget {m n L γ ε : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hlt : γ < 1) (he : 0 < ε) (he' : ε ≤ 1 / Real.sqrt (1-γ))
    (h : 4096*m / (1-γ)^3 * (L / ε^2) ≤ m*n) :
    256 * (L/n) ≤ (1-γ)^2 ∧ 52 * Real.sqrt ((1-γ)⁻¹ ^ 3 * (L/n)) ≤ ε := by
  have hd := sub_pos.mpr hlt
  have hu : 4096 * (L/n) ≤ (1-γ)^3 * ε^2 := by
    apply (mul_le_mul_iff_right₀ hm).mp
    field_simp at h ⊢
    linarith only [h]
  constructor
  · have a := (le_div_iff₀ (Real.sqrt_pos.mpr hd)).mp he'
    have b := pow_le_pow_left₀ (mul_nonneg he.le (Real.sqrt_nonneg _)) a 2
    rw [mul_pow,Real.sq_sqrt hd.le,one_pow] at b
    linarith only [hu,mul_le_mul_of_nonneg_left b (sq_nonneg (1-γ)),sq_nonneg (1-γ)]
  · rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ)<52)]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [inv_pow,← div_eq_inv_mul]
    field_simp at hu ⊢
    linarith only [hu,show 0 ≤ (1-γ)^3 * ε^2 * n by positivity]
end

section
variable {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace Ω]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {N : ℕ} [NeZero N]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Kernel (S × A) S) [IsMarkovKernel P]
    (X : S × A → Fin N → Ω → S) (r : S × A → ℝ) (γ δ ε : ℝ)

/-- A common event controls the value and every deterministic empirical optimizer. -/
theorem discounted_sample_results :
  Nonempty S → Nonempty A →
  (∀ x i, Measurable (X x i)) → (∀ x, iIndepFun (X x) μ) →
  iIndepFun (fun x ω i => X x i ω) μ →
  (∀ x i, μ.map (X x i) = P x) →
  (∀ x, r x ∈ Set.Icc 0 1) → 0 ≤ γ → γ < 1 → 0 < δ → δ < 1 →
  0 < ε →
  4096 * (Fintype.card S : ℝ) * Fintype.card A / (1-γ)^3 *
    (Real.log (4096 * Fintype.card S * Fintype.card A / δ) / ε^2) ≤
      (Fintype.card S : ℝ) * Fintype.card A * N →
  ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧ ∀ ω ∈ E,
    let H := sampledKernel X ω
    (ε ≤ 1 → ‖topQ H r γ - topQ P r γ‖ ≤ ε) ∧
    (ε ≤ 1 / Real.sqrt (1-γ) → ∀ g : S → A,
      stateValue H (Kernel.deterministic g (measurable_of_countable g)) r γ = topV H r γ →
      ‖evalQ P r γ g - topQ P r γ‖ ≤ ε) := by
  intro hs ha hx hi hj hl hr hγ hlt hd hd' he h
  letI : Nonempty S := hs
  letI : Nonempty A := ha
  let m := (Fintype.card S:ℝ) * Fintype.card A
  let L := Real.log (4096 * Fintype.card S * Fintype.card A / δ)
  have hm : 1 ≤ m := by
    unfold m
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (Fintype.card_pos (α := S)).ne' (Fintype.card_pos (α := A)).ne')
  have hL : 0 < L := Real.log_pos ((lt_div_iff₀ hd).mpr (by unfold m at hm; linarith))
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hdg := sub_pos.mpr hlt
  obtain ⟨E,me,pe,b⟩ := rate_results μ P X r γ (576*δ/4096) hs ha hx hi hl hr hγ hlt
    (by positivity) (by linarith)
  obtain ⟨F,mf,pf,cf⟩ := fixed_check_results μ P X r γ (4*δ/4096) hs ha hx hi hl hr hγ hlt
    (by positivity) (by linarith)
  obtain ⟨G,mg,pg,cg⟩ := fitted_check_results μ P X r γ (6*δ/4096) hs ha hx hi hj hl hr hγ hlt
    (by positivity) (by linarith)
  have q (a : ℝ) (ha' : 0 < a) :
      Real.log (a * Fintype.card S * Fintype.card A / (a * δ / 4096)) = L := by
    unfold L
    congr 1
    field_simp
  simp only [q 576 (by norm_num)] at b
  simp only [q 4 (by norm_num)] at cf
  simp only [q 6 (by norm_num)] at cg
  refine ⟨(E ∩ F) ∩ G,(me.inter mf).inter mg,?_,?_⟩
  · have h₁ := measureReal_union_add_inter (μ := μ) (s := E) mf
    have h₂ := measureReal_union_add_inter (μ := μ) (s := E ∩ F) mg
    linarith only [hd,pe,pf,pg,h₁,h₂,measureReal_le_one (μ := μ) (s := E ∪ F),
      measureReal_le_one (μ := μ) (s := (E ∩ F) ∪ G)]
  intro ω hw H
  nth_rw 1 [mul_assoc (4096:ℝ) (Fintype.card S) (Fintype.card A)] at h
  change 4096*m / (1-γ)^3 * (L / ε^2) ≤ m*N at h
  have hm0 : 0 < m := by linarith
  constructor
  · intro he'
    rw [norm_sub_rev]
    apply (b ω hw.1.1).trans
    apply sample_budget hm0 hn hγ hlt he he'
    apply le_trans _ h
    gcongr
    norm_num
  · intro he' g hg
    obtain ⟨hc,hw'⟩ := discounted_budget hm0 hn hlt he he' h
    exact (planning_bridge_results P H r γ (L/N) ha hr hγ hlt (by positivity) hc
      (cf ω hw.1.2) (cg ω hw.2) g hg).trans hw'
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P H : Kernel (S × A) S) [IsMarkovKernel P] [IsMarkovKernel H]
    (π : Kernel S A) [IsMarkovKernel π] {r : S × A → ℝ} {γ : ℝ}

/-- Choose a tied empirical optimizer whose true value is no greater than that of the mixture. -/
theorem lower_selector (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (hπ : stateValue H π r γ = topV H r γ) :
    ∃ g : S → A,
      stateValue H (Kernel.deterministic g (measurable_of_countable g)) r γ = topV H r γ ∧
      evalQ P r γ g ≤ actionValue P π r γ := by
  obtain ⟨v,q,f,c⟩ := candidate_exists H hr hγ hlt
  obtain ⟨_,hv,_⟩ := c.identify hr hγ hlt
  have hq : actionValue H π r γ = q := by
    funext x
    rw [(stationary_consistency H π hr hγ hlt).2,hπ,hv,c.update]
  have aux (s : S) : ∃ a, q (s,a) = v s ∧ actionValue P π r γ (s,a) ≤ stateValue P π r γ s := by
    have he := (stationary_consistency H π hr hγ hlt).1 s
    rw [hπ,hv,hq] at he
    have hz : (fun a => v s - q (s,a)) =ᵐ[π s] 0 := by
      apply (integral_eq_zero_iff_of_nonneg (fun a => sub_nonneg.mpr (c.upper s a))
        (table_integrable _ _)).mp
      rw [integral_sub (integrable_const _) (table_integrable _ _),
        integral_const,probReal_univ,one_smul,← he,sub_self]
    obtain ⟨a,ha,hle⟩ := exists_notMem_null_le_integral
      (table_integrable (fun a => actionValue P π r γ (s,a)) (π s)) (ae_iff.mp hz)
    change ¬ ¬ v s - q (s,a) = 0 at ha
    rw [(stationary_consistency P π hr hγ hlt).1]
    exact ⟨a,(sub_eq_zero.mp (not_not.mp ha)).symm,hle⟩
  choose g hg hu using aux
  have cg : Candidate H r γ v q g := ⟨c.boundedV,c.boundedQ,c.update,hg,c.upper⟩
  refine ⟨g,?_,?_⟩
  · funext s
    rw [hv,deterministic_consistency H g hr hγ hlt,cg.stationary_action hr hγ hlt,hg]
  · apply policy_order P (r := r) hγ hlt g _ _ (fun x => (fixed_policy_step P hr hγ hlt g x).le)
    intro x
    refine le_trans ?_ ((stationary_consistency P π hr hγ hlt).2 x).ge
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (integral_mono (table_integrable _ _) (table_integrable _ _) hu) hγ)
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (π : Kernel S A) [IsMarkovKernel π] {r : S × A → ℝ} {γ : ℝ}

/-- Compare any stationary mixture to an action attaining at least its mean at each state. -/
theorem mixed_le_top (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1) :
    actionValue P π r γ ≤ topQ P r γ := by
  have aux (s : S) : ∃ a, stateValue P π r γ s ≤ actionValue P π r γ (s,a) := by
    rw [(stationary_consistency P π hr hγ hlt).1]
    exact exists_integral_le (table_integrable _ _)
  choose f hf using aux
  have h (x) : actionValue P π r γ x ≤ r x + γ * ∫ s, actionValue P π r γ (s,f s) ∂P x := by
    refine ((stationary_consistency P π hr hγ hlt).2 x).trans_le ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (integral_mono (table_integrable _ _) (table_integrable _ _) hf) hγ)
  intro x
  exact (policy_order P hγ hlt f _ _ h (fun y => (fixed_policy_step P hr hγ hlt f y).ge)
    x).trans (sub_nonneg.mp (policy_gap P hr hγ hlt f x).1)
end

section
variable {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace Ω]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {N : ℕ} [NeZero N]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Kernel (S × A) S) [IsMarkovKernel P]
    (X : S × A → Fin N → Ω → S) (r : S × A → ℝ) (γ δ ε : ℝ)

/-- Theorem 2.6. The same event works for every exact stationary empirical optimizer. -/
theorem random_sample_results :
  Nonempty S → Nonempty A →
  (∀ x i, Measurable (X x i)) → (∀ x, iIndepFun (X x) μ) →
  iIndepFun (fun x ω i => X x i ω) μ →
  (∀ x i, μ.map (X x i) = P x) →
  (∀ x, r x ∈ Set.Icc 0 1) → 0 ≤ γ → γ < 1 → 0 < δ → δ < 1 →
  0 < ε →
  4096 * (Fintype.card S : ℝ) * Fintype.card A / (1-γ)^3 *
    (Real.log (4096 * Fintype.card S * Fintype.card A / δ) / ε^2) ≤
      (Fintype.card S : ℝ) * Fintype.card A * N →
  ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧ ∀ ω ∈ E,
    let H := sampledKernel X ω
    (ε ≤ 1 → ‖topQ H r γ - topQ P r γ‖ ≤ ε) ∧
    (ε ≤ 1 / Real.sqrt (1-γ) → ∀ (π : Kernel S A) [IsMarkovKernel π],
      stateValue H π r γ = topV H r γ →
      ‖actionValue P π r γ - topQ P r γ‖ ≤ ε) := by
  intro hs ha hx hi hj hl hr hγ hlt hd hd' he h
  letI : Nonempty A := ha
  obtain ⟨E,me,pe,b⟩ := discounted_sample_results μ P X r γ δ ε
    hs ha hx hi hj hl hr hγ hlt hd hd' he h
  refine ⟨E,me,pe,?_⟩
  intro ω hw H
  refine ⟨(b ω hw).1,?_⟩
  intro he' π hπ hg
  obtain ⟨g,hg',le⟩ := lower_selector P H π hr hγ hlt hg
  have t := (b ω hw).2 he' g hg'
  apply (pi_norm_le_iff_of_nonneg he.le).mpr
  intro x
  have a := (norm_le_pi_norm _ x).trans t
  simp only [Real.norm_eq_abs,Pi.sub_apply,abs_le] at a ⊢
  exact ⟨a.1.trans (sub_le_sub_right (le x) _),(sub_nonpos.mpr
    (mixed_le_top P π hr hγ hlt x)).trans he.le⟩
end

end BanditRLProof.DiscountedRL

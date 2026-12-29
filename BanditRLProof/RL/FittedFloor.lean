import BanditRLProof.RL.FittedGuarantee
import BanditRLProof.RL.PlanningValue
/-!
Agarwal et al., June 27, 2026, a sufficient repair for Lemma 4.4 and Theorem 4.3.
On finite spaces, require at least 1/C logging mass on each pair. This
is stronger than the printed normalized occupancy condition at the same C.
The regression event works for all finite prefixes on one log.
-/

open MeasureTheory ProbabilityTheory
open BanditRLProof.DiscountedRL.FittedControl BanditRLProof.DiscountedRL.FittedGuarantee
noncomputable section
namespace BanditRLProof.DiscountedRL.FittedFloor

section
theorem bridge :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [Nonempty A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (r : S × A → ℝ) (γ : ℝ),
    0 < γ → γ < 1 → (∀ x, r x ∈ Set.Icc 0 1) → ∀ f : S → A,
      historyV P (fixedRule f) r γ =
        stateValue P (Kernel.deterministic f (measurable_of_countable f)) r γ := by
  intro S A _ _ _ _ _ _ _ P _ r γ hγ hlt hr f
  let π := Kernel.deterministic f (measurable_of_countable f)
  let Q := actionValue P π r γ
  let K := evolve P (fixedRule f)
  have hb (z : Record S A) : |Q z.now| ≤ (1-γ)⁻¹ := by
    have h := actionValue_bounds P π hr hγ.le hlt z.now
    rw [abs_of_nonneg h.1]
    exact h.2
  have he (z : Record S A) :
      r z.now + γ * (∫ y, Q y.now ∂K z) = Q z.now := by
    have hi : Integrable (fun y => Q y.now) (K z) :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable _
        (Filter.Eventually.of_forall fun y => by simpa using hb y)
    have hh (s : S) : (∫ y, Q y.now ∂draw (fixedRule f) (z.now :: z.past) s) =
        stateValue P π r γ s := by
      change (∫ y, Q y.now ∂(Measure.dirac (f s)).map
        (fun a => (⟨z.now :: z.past,s,a⟩ : Record S A))) = _
      rw [Measure.map_dirac,integral_dirac]
      exact (deterministic_consistency P f hr hγ.le hlt s).symm
    have hcomp : (∫ y, Q y.now ∂K z) =
        ∫ s, (∫ y, Q y.now ∂draw (fixedRule f) (z.now :: z.past) s) ∂P z.now :=
      Kernel.integral_comp (η := draw (fixedRule f) (z.now :: z.past)) (κ := P) (a := z.now) hi
    rw [hcomp]
    simp only [hh]
    exact ((stationary_consistency P π hr hγ.le hlt).2 z.now).symm
  have eq := point_eq_potential K (fun z => hr z.now) hγ.le hlt hb he
  funext s
  rw [historyV_average _ hr hγ.le hlt]
  change (∫ z, fromPoint K (fun y => r y.now) γ z
    ∂(Measure.dirac (f s)).map (fun a => (⟨[],s,a⟩ : Record S A))) = _
  rw [Measure.map_dirac,integral_dirac,eq]
  exact (deterministic_consistency P f hr hγ.le hlt s).symm
end

section
theorem atom_loss {X : Type*} [MeasurableSpace X] [Fintype X]
    [MeasurableSingletonClass X] (ν : Measure X) [IsProbabilityMeasure ν] {C : ℝ}
    (hc : 0 ≤ C) (floor : ∀ x, 1 ≤ C * ν.real {x}) (u : X → ℝ) (x : X) :
    |u x| ≤ Real.sqrt C * Real.sqrt (∫ y, u y ^ 2 ∂ν) := by
  have hi : 0 ≤ ∫ y, u y ^ 2 ∂ν := integral_nonneg (fun _ => sq_nonneg _)
  have ht : ν.real {x} * u x ^ 2 ≤ ∫ y, u y ^ 2 ∂ν := by
    rw [integral_fintype (Integrable.of_finite)]
    simp only [smul_eq_mul]
    exact Finset.single_le_sum (f := fun y => ν.real {y} * u y ^ 2)
      (fun y _ => mul_nonneg measureReal_nonneg (sq_nonneg _)) (Finset.mem_univ x)
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt hc,Real.sq_sqrt hi]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hc)
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (sq_nonneg _) (floor x)

theorem constant_cost {X : Type*} [MeasurableSpace X] [Fintype X]
    [MeasurableSingletonClass X] (ν : Measure X) [IsProbabilityMeasure ν] {C : ℝ}
    (floor : ∀ x, 1 ≤ C * ν.real {x}) : (Fintype.card X : ℝ) ≤ C := by
  have h : ∑ x : X, ν.real {x} = 1 := by
    have he := integral_fintype (μ := ν) (f := fun _ : X => (1:ℝ)) (Integrable.of_finite)
    simpa only [integral_const,probReal_univ,one_smul,smul_eq_mul,mul_one] using he.symm
  have hi := Finset.sum_le_sum (s := Finset.univ) (fun x _ => floor x)
  simpa [← Finset.mul_sum,h] using hi

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [Nonempty A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] {r : S × A → ℝ} {γ : ℝ}
omit [Nonempty A] [IsMarkovKernel P] in
theorem norm_residual (ν : Measure (S × A)) [IsProbabilityMeasure ν] {C : ℝ}
    (hc : 0 ≤ C) (floor : ∀ x, 1 ≤ C * ν.real {x})
    (g f : S × A → ℝ) :
    ‖f - backup P r γ g‖ ≤ Real.sqrt C * Real.sqrt (error P r γ ν g f) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro x
  rw [Real.norm_eq_abs]
  exact atom_loss ν hc floor (f - backup P r γ g) x
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [Nonempty A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] {r : S × A → ℝ} {γ : ℝ}
theorem initial_gap (hγ : 0 < γ) (hlt : γ < 1) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (q : S × A → ℝ) (hq : ∀ x, q x ∈ Set.Icc 0 ((1-γ)⁻¹)) :
    ‖q - topQ P r γ‖ ≤ (1-γ)⁻¹ := by
  obtain ⟨v,u,f,c⟩ := candidate_exists P hr hγ.le hlt
  rw [(c.identify hr hγ.le hlt).1]
  apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hlt.le))).mpr
  intro x
  rw [Real.norm_eq_abs,Pi.sub_apply,← c.stationary_action hr hγ.le hlt x]
  have h := actionValue_bounds P (Kernel.deterministic f (measurable_of_countable f)) hr hγ.le hlt x
  exact abs_le.mpr ⟨by linarith [h.2,(hq x).1],by linarith [h.1,(hq x).2]⟩

theorem noisy_sweep (hγ : 0 < γ) (hlt : γ < 1) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (q : ℕ → S × A → ℝ) (K : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (hq : ∀ x, q 0 x ∈ Set.Icc 0 ((1-γ)⁻¹))
    (h : ∀ t < K, ‖q (t+1) - backup P r γ (q t)‖ ≤ b) :
    ‖q K - topQ P r γ‖ ≤ b/(1-γ) + γ^K * (1-γ)⁻¹ := by
  have hd := sub_pos.mpr hlt
  have hfix : backup P r γ (topQ P r γ) = topQ P r γ := by
    obtain ⟨v,u,f,c⟩ := candidate_exists P hr hγ.le hlt
    obtain ⟨hu,_,hm⟩ := c.identify hr hγ.le hlt
    rw [hu]
    exact Candidate.fixed_backup P c hm
  induction K with
  | zero =>
    rw [pow_zero,one_mul]
    exact (initial_gap P hγ hlt hr _ hq).trans (le_add_of_nonneg_left (by positivity))
  | succ k ih =>
    have hc := backup_contraction P r hγ.le (q k) (topQ P r γ)
    rw [hfix] at hc
    have tr := dist_triangle (q (k+1)) (backup P r γ (q k)) (topQ P r γ)
    simp only [dist_eq_norm] at tr
    apply tr.trans
    refine (add_le_add (h k (by omega))
      (hc.trans (mul_le_mul_of_nonneg_left (ih (fun t ht => h t (by omega))) hγ.le))).trans ?_
    rw [pow_succ']
    exact le_of_eq (by field_simp; ring)
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [Nonempty A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] {r : S × A → ℝ} {γ : ℝ}
theorem integrated_loss (hγ : 0 < γ) (hlt : γ < 1) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (μ : Measure S) [IsProbabilityMeasure μ] (q : S × A → ℝ) (f : S → A) (hf : greedyFor q f) :
    (∫ s, topV P r γ s ∂μ) - (∫ s, historyV P (fixedRule f) r γ s ∂μ) ≤
      2 * ‖q - topQ P r γ‖ / (1-γ) := by
  rw [bridge P r γ hγ hlt hr f,← integral_sub (table_integrable _ μ) (table_integrable _ μ)]
  let b := 2 * ‖q - topQ P r γ‖ / (1-γ)
  let π := Kernel.deterministic f (measurable_of_countable f)
  have h (s : S) : topV P r γ s - stateValue P π r γ s ≤ b :=
    sub_le_comm.mp (greedy_loss P hr hγ.le hlt q f hf s)
  have hi := integral_mono (μ := μ) (table_integrable _ μ) (integrable_const b) h
  rwa [integral_const,probReal_univ,one_smul] at hi

theorem policy_bound :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [Nonempty A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (r : S × A → ℝ) (γ : ℝ)
    (μ : Measure S) [IsProbabilityMeasure μ] (ν : Measure (S × A)) [IsProbabilityMeasure ν]
    (C : ℝ), 0 < γ → γ < 1 → (∀ x, r x ∈ Set.Icc 0 1) →
    1 ≤ C → (∀ x, 1 ≤ C * ν.real {x}) →
    ∀ (q : ℕ → S × A → ℝ) (K : ℕ) (ε : ℝ), 0 ≤ ε →
      (∀ x, q 0 x ∈ Set.Icc 0 ((1-γ)⁻¹)) →
      (∀ t < K, Real.sqrt (error P r γ ν (q t) (q (t+1))) ≤ ε) →
      ∀ f, greedyFor (q K) f →
        (∫ s, topV P r γ s ∂μ) - (∫ s, historyV P (fixedRule f) r γ s ∂μ) ≤
          2 * Real.sqrt C * ε / (1-γ)^2 + 2 * γ^K * (1-γ)⁻¹ / (1-γ) := by
  intro S A _ _ _ _ _ _ _ P _ r γ μ _ ν _ C hγ hlt hr hc floor q K ε he hq h f hf
  have hc' := le_trans zero_le_one hc
  have hb : ∀ t < K, ‖q (t+1) - backup P r γ (q t)‖ ≤ Real.sqrt C * ε := by
    intro t ht
    exact (norm_residual P ν hc' floor (q t) (q (t+1))).trans
      (mul_le_mul_of_nonneg_left (h t ht) (Real.sqrt_nonneg _))
  have hn := noisy_sweep P hγ hlt hr q K _ (by positivity : 0 ≤ Real.sqrt C * ε) hq hb
  have hd := sub_pos.mpr hlt
  refine (integrated_loss P hγ hlt hr μ (q K) f hf).trans ?_
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2)) hd.le).trans ?_
  exact le_of_eq (by field_simp)
end

section
theorem split_cost {C : ℝ} (hc : 0 ≤ C) (a b : ℝ) :
    Real.sqrt C * Real.sqrt (a+b) ≤ Real.sqrt (C*a) + Real.sqrt (C*b) := by
  rw [← Real.sqrt_mul hc,mul_add]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have h (x : ℝ) : x ≤ Real.sqrt x ^ 2 := by rw [Real.sq_sqrt']; exact le_max_left _ _
  nlinarith [h (C*a),h (C*b),mul_nonneg (Real.sqrt_nonneg (C*a)) (Real.sqrt_nonneg (C*b))]

theorem learned :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [Nonempty A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (r : S × A → ℝ) (γ : ℝ)
    (μ : Measure S) [IsProbabilityMeasure μ] (ν : Measure (S × A)) [IsProbabilityMeasure ν]
    (C : ℝ), 0 < γ → γ < 1 → (∀ x, r x ∈ Set.Icc 0 1) →
    1 ≤ C → (∀ x, 1 ≤ C * ν.real {x}) →
    ∀ (F : Finset (S × A → ℝ)) (n : ℕ) (δ : ℝ), F.Nonempty →
      (∀ g ∈ F, ∀ x, g x ∈ Set.Icc 0 ((1-γ)⁻¹)) → 0 < n → 0 < δ → δ < 1 →
      ∃ G : Set (Fin n → (S × A) × S), MeasurableSet G ∧ 1-δ ≤ (dataset P ν n).real G ∧
        ∀ D ∈ G, ∀ (q : ℕ → S × A → ℝ) (K : ℕ), q 0 ∈ F →
          (∀ t < K, q (t+1) ∈ F ∧ ∀ u ∈ F,
            empirical γ (logged r D) (q t) (q (t+1)) ≤ empirical γ (logged r D) (q t) u) →
          ∀ f, greedyFor (q K) f →
            (∫ s, topV P r γ s ∂μ) - (∫ s, historyV P (fixedRule f) r γ s ∂μ) ≤
              2 / (1-γ)^2 *
                (Real.sqrt (20*C*((1-γ)⁻¹)^2 * Real.log (2*(F.card:ℝ)^2/δ) / n) +
                 Real.sqrt (3*C*inherent P r γ ν F)) +
              2 * γ^K * (1-γ)⁻¹ / (1-γ) := by
  intro S A _ _ _ _ _ _ _ P _ r γ μ _ ν _ C hγ hlt hr hc floor F n δ hne hF hn hp hd
  obtain ⟨G,hm,hp',hG⟩ := uniform_bound P r γ ν F n δ hγ hlt hr hne hF hn hp hd
  refine ⟨G,hm,hp',?_⟩
  intro D hD q K hq hf f hgreedy
  let a := 20*((1-γ)⁻¹)^2 * Real.log (2*(F.card:ℝ)^2/δ) / n
  let b := 3*inherent P r γ ν F
  have hb (t : ℕ) (ht : t < K) :
      Real.sqrt (error P r γ ν (q t) (q (t+1))) ≤ Real.sqrt (a+b) := by
    have hx : q t ∈ F := by
      cases t with
      | zero => exact hq
      | succ j => exact (hf j (by omega)).1
    exact Real.sqrt_le_sqrt (hG D hD _ hx _ (hf t ht).1 (hf t ht).2)
  apply (policy_bound P r γ μ ν C hγ hlt hr hc floor q K (Real.sqrt (a+b))
    (Real.sqrt_nonneg _) (hF _ hq) hb f hgreedy).trans
  apply add_le_add_left
  rw [mul_assoc, ← div_mul_eq_mul_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (split_cost (zero_le_one.trans hc) a b).trans
  exact le_of_eq (by dsimp only [a,b]; congr 2 <;> ring)
end

end BanditRLProof.DiscountedRL.FittedFloor

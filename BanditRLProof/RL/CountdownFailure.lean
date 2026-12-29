import BanditRLProof.RL.Pulse
/-!
Agarwal et al., June 27, 2026, Lemma 4.4 and Theorem 4.3 (printed pp. 54-56).
A counterexample for the normalized discounted occupancy in Assumption 4.1.
A full batch forces the same fitted path for every minimizing choice from
one legal initialization. At round 1000 the greedy rule waits forever.
For the independent pair law the probability of any successful choice
is below one half, even if fitting is required only up to the stopping time.
The fixed-class regression guarantee in Lemma 4.5 is unaffected.
-/

open MeasureTheory ProbabilityTheory
open BanditRLProof.DiscountedRL.Countdown BanditRLProof.DiscountedRL.FittedControl
open BanditRLProof.DiscountedRL.HistoryCoverage BanditRLProof.DiscountedRL.Pulse
noncomputable section
namespace BanditRLProof.DiscountedRL.CountdownFailure

section
/-- Compare the initial optimum with the return of a stationary deterministic choice. -/
def valueLoss (f : Level → Bool) : ℝ :=
  topV step gain (99/100) initial - historyV step (fixedRule f) gain (99/100) initial

/-- Lemma 4.4 evaluated at the proved bound on each residual norm. -/
def comparison : ℝ :=
  2 * Real.sqrt (2301/100) * Real.sqrt (3/15340000) / (1-99/100)^2 +
    2 * (99/100)^1000 * 100 / (1-99/100)

/-- Theorem 4.3 evaluated with the actual class size and inherent error, K equal to 1000 and delta one half. -/
def guarantee (n : ℕ) : ℝ :=
  2 / (1-99/100)^2 *
    (Real.sqrt (20*(2301/100)*100^2 * Real.log (2*(family.card:ℝ)^2*1000/(1/2)) / n) +
      Real.sqrt (3*(2301/100)*inherent step gain (99/100) logging family)) +
    2 * (99/100)^1000 * 100 / (1-99/100)

/-- Success even when allowed to choose any legal path from table zero and any greedy output. -/
def possible (n : ℕ) : Set (Fin n → Pair) :=
  {D | ∃ q : ℕ → Pair → ℝ, q 0 = table 0 ∧ fits (99/100) family (batch D) q ∧
    ∃ f, greedyFor (q 1000) f ∧ valueLoss f ≤ guarantee n}

end

section
theorem strict_row (t : ℕ) (f : Pair → ℝ) (hf : f ∈ family) (x : Pair)
    (hne : table (t+1) x ≠ f x) :
    (table (t+1) x - backup step gain (99/100) (table t) x)^2 <
    (f x - backup step gain (99/100) (table t) x)^2 := by
  by_cases hw : waitAt x
  · have h : backup step gain (99/100) (table t) x = table (t+1) x := by
      rw [show x = (initial,false) from hw,waiting_backup]
    rw [h,sub_self,zero_pow (by decide : 2 ≠ 0)]
    exact sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))
  obtain ⟨k,rfl⟩ := represent hf
  rw [moving_backup t x hw]
  simp only [table,if_neg hw] at hne ⊢
  split_ifs at * <;> norm_num at *

theorem unique_step {n : ℕ} {D : Fin n → Pair} (hd : Function.Surjective D)
    (t : ℕ) (f : Pair → ℝ) (hf : f ∈ family)
    (h : empirical (99/100) (batch D) (table t) f ≤
      empirical (99/100) (batch D) (table t) (table (t+1))) :
    f = table (t+1) := by
  funext x
  by_contra he
  apply (not_lt_of_ge h)
  apply Finset.sum_lt_sum
  · intro i _
    have hi := nearest t f hf (D i)
    rw [actual_label] at hi
    exact hi
  · obtain ⟨i,rfl⟩ := hd x
    have hi := strict_row t f hf (D i) (Ne.symm he)
    rw [actual_label] at hi
    exact ⟨i,Finset.mem_univ _,hi⟩

theorem finite_path :
  ∀ (n : ℕ) (D : Fin n → Pair), Function.Surjective D →
    ∀ (K : ℕ) (q : ℕ → Pair → ℝ), q 0 = table 0 →
      (∀ t < K, q (t+1) ∈ family ∧ ∀ f ∈ family,
        empirical (99/100) (batch D) (q t) (q (t+1)) ≤ empirical (99/100) (batch D) (q t) f) →
      q K = table K := by
  intro n D hd K q hq hh
  induction K with
  | zero => exact hq
  | succ k ih =>
    have hprev := ih (fun t ht => hh t (by omega))
    obtain ⟨hf,h⟩ := hh k (by omega)
    rw [hprev] at h
    exact unique_step hd k _ hf (h _ (member (k+1)))

theorem unique_path :
  ∀ (n : ℕ) (D : Fin n → Pair), Function.Surjective D →
    ∀ q : ℕ → Pair → ℝ, q 0 = table 0 → fits (99/100) family (batch D) q → q = table := by
  intro n D hd q hq h
  funext k
  exact finite_path n D hd k q hq (fun t _ => ⟨h.1 _,h.2 t⟩)
end

section
theorem miss_power {n : ℕ} (hn : 10^15 ≤ n) :
    ((2300:ℝ)/2301)^n ≤ 1/5000 := by
  have hn' : (10:ℝ)^15 ≤ n := by exact_mod_cast hn
  have h := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/2300) n
  have h1 : (5000:ℝ) ≤ (1+1/2300)^n := by
    apply le_trans _ h
    linarith
  rw [show (2300:ℝ)/2301 = (1+1/2300)⁻¹ by norm_num,inv_pow,one_div (5000:ℝ)]
  exact inv_anti₀ (by norm_num) h1

theorem miss_pair {n : ℕ} (hn : 10^15 ≤ n) (x : Pair) :
    (Measure.pi (fun _ : Fin n => logging)).real
      (Set.pi Set.univ (fun _ : Fin n => ({x} : Set Pair)ᶜ)) ≤ 1/5000 := by
  haveI := mass.1
  have hx : 1/2301 ≤ logging.real {x} := by
    by_cases h : transient x
    · exact ((mass.2 x).1 h).ge
    rw [(mass.2 x).2 h]
    norm_num
  have hu : logging.real ({x} : Set Pair)ᶜ ≤ 2300/2301 := by
    rw [probReal_compl_eq_one_sub (measurableSet_singleton _)]
    linarith
  rw [measureReal_def,Measure.pi_pi,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,ENNReal.toReal_pow]
  exact (pow_le_pow_left₀ measureReal_nonneg hu n).trans (miss_power hn)

theorem missing {n : ℕ} (hn : 10^15 ≤ n) (E : Set (Fin n → Pair))
    (hE : ∀ D ∈ E, ¬ Function.Surjective D) :
    (Measure.pi (fun _ : Fin n => logging)).real E < 1/2 := by
  haveI := mass.1
  let A := fun x : Pair => Set.pi Set.univ (fun _ : Fin n => ({x} : Set Pair)ᶜ)
  have sub : E ⊆ ⋃ x, A x := by
    intro D hd
    have h := hE D hd
    unfold Function.Surjective at h
    push Not at h
    obtain ⟨x,hx⟩ := h
    exact Set.mem_iUnion.mpr ⟨x,fun i _ => hx i⟩
  apply lt_of_le_of_lt (measureReal_mono sub)
  apply lt_of_le_of_lt (measureReal_iUnion_fintype_le A)
  apply lt_of_le_of_lt (Finset.sum_le_sum (fun x _ => miss_pair hn x))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  norm_num [Pair,Level]
end

section
theorem truncation :
    2 * ((99:ℝ)/100)^1000 * 100 / (1-99/100) < 1 := by
  have h : ((99:ℝ)/100)^100 ≤ 37/100 := by norm_num
  have hpow := pow_le_pow_left₀ (by positivity) h 10
  rw [← pow_mul] at hpow
  change ((99:ℝ)/100)^1000 ≤ _ at hpow
  have endpt : ((37:ℝ)/100)^10 < 1/20000 := by norm_num
  apply (div_lt_iff₀ (by norm_num : (0:ℝ) < 1-99/100)).mpr
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left (hpow.trans_lt endpt) (by norm_num : (0:ℝ) < 2))
    (by norm_num : (0:ℝ) < 100))
  norm_num

theorem term_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (h : 20000^2*a < b^2) : 2/(1-(99:ℝ)/100)^2 * Real.sqrt a < b := by
  have h0 : 2/(1-(99:ℝ)/100)^2 = 20000 := by norm_num
  rw [h0]
  apply lt_of_pow_lt_pow_left₀ 2 hb.le
  rw [mul_pow,Real.sq_sqrt ha]
  exact h

theorem comparison_small : comparison < 44 := by
  have h := term_bound (a := (2301/100)*(3/15340000)) (b := 43) (by norm_num)
    (by norm_num) (by norm_num)
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2301/100)] at h
  unfold comparison
  calc
    _ = 2/(1-(99:ℝ)/100)^2 * (Real.sqrt (2301/100) * Real.sqrt (3/15340000)) +
        2 * (99/100)^1000 * 100 / (1-99/100) := by rw [div_mul_eq_mul_div,← mul_assoc]
    _ < 43 + 1 := add_lt_add h truncation
    _ = 44 := by norm_num

theorem top_loss (f : Level → Bool) (hf : greedyFor (table 1000) f) : valueLoss f = 100 := by
  rw [valueLoss,loss.2.1,loss.2.2 f (forced f hf),sub_zero]

theorem propagation :
  covers step (Measure.dirac initial) (99/100) logging (2301/100) ∧
  (∀ t < 1000, Real.sqrt (error step gain (99/100) logging (table t) (table (t+1))) ≤
    Real.sqrt (3/15340000)) ∧
  (∀ t, greedyFor (table t) (rule t)) ∧
  comparison < 44 ∧ valueLoss (rule 1000) = 100 ∧ comparison < valueLoss (rule 1000) := by
  have h := top_loss _ (selects 1000)
  exact ⟨coverage.2,fun t _ => Real.sqrt_le_sqrt (residual_step t),selects,
    comparison_small,h,by rw [h]; exact comparison_small.trans (by norm_num)⟩
end

section
theorem log_ceiling :
    Real.log (2*(family.card:ℝ)^2*1000/(1/2)) ≤ 40 := by
  have hlo : 1 ≤ (family.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr properties.1
  have hhi : (family.card:ℝ) ≤ 1003 := by exact_mod_cast properties.2.1
  have h : 2*(family.card:ℝ)^2*1000/(1/2) ≤ 2^40 := by
    have h' := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) family.card) hhi 2
    linarith
  have ha : 0 < (family.card:ℝ) := by linarith
  apply le_trans (Real.log_le_log (by positivity) h)
  rw [Real.log_pow]
  have hb := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num
  linarith

theorem statistical {n : ℕ} (hn : 10^15 ≤ n) :
    2/(1-(99:ℝ)/100)^2 *
      Real.sqrt (20*(2301/100)*100^2 * Real.log (2*(family.card:ℝ)^2*1000/(1/2)) / n) < 9 := by
  have h : (10:ℝ)^15 ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  have h1 := mul_le_mul_of_nonneg_left log_ceiling
    (by norm_num : (0:ℝ) ≤ 20*(2301/100)*100^2)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h1 hn'.le)) (by norm_num : (0:ℝ) ≤ 2/(1-99/100)^2))
  apply term_bound (by positivity) (by norm_num)
  rw [← mul_div_assoc]
  exact (div_lt_iff₀ hn').mpr (by linarith)

theorem approximation :
    2/(1-(99:ℝ)/100)^2 *
      Real.sqrt (3*(2301/100)*inherent step gain (99/100) logging family) < 74 := by
  have hi := mul_le_mul_of_nonneg_left residual.2 (by norm_num : (0:ℝ) ≤ 3*(2301/100))
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hi)
    (by norm_num : (0:ℝ) ≤ 2/(1-99/100)^2))
  exact term_bound (by norm_num) (by norm_num) (by norm_num)

theorem guarantee_small {n : ℕ} (hn : 10^15 ≤ n) : guarantee n < 84 := by
  rw [guarantee,mul_add]
  exact (add_lt_add (add_lt_add (statistical hn) approximation) truncation).trans_le (by norm_num)
end

section
theorem fixed_failure {n : ℕ} (hn : 10^15 ≤ n)
    (f : Level → Bool) (hf : greedyFor (table 1000) f) : guarantee n < valueLoss f := by
  rw [top_loss f hf]
  exact (guarantee_small hn).trans (by norm_num)

theorem finite_failure {n : ℕ} (hn : 10^15 ≤ n) (D : Fin n → Pair)
    (hd : Function.Surjective D) (q : ℕ → Pair → ℝ) (hq : q 0 = table 0)
    (hh : ∀ t < 1000, q (t+1) ∈ family ∧ ∀ f ∈ family,
      empirical (99/100) (batch D) (q t) (q (t+1)) ≤ empirical (99/100) (batch D) (q t) f)
    (f : Level → Bool) (hf : greedyFor (q 1000) f) : guarantee n < valueLoss f := by
  rw [finite_path n D hd 1000 q hq hh] at hf
  exact fixed_failure hn f hf

theorem prefix_probability {n : ℕ} (hn : 10^15 ≤ n) :
    (Measure.pi (fun _ : Fin n => logging)).real
      {D | ∃ q : ℕ → Pair → ℝ, q 0 = table 0 ∧
        (∀ t < 1000, q (t+1) ∈ family ∧ ∀ f ∈ family,
          empirical (99/100) (batch D) (q t) (q (t+1)) ≤ empirical (99/100) (batch D) (q t) f) ∧
        ∃ f, greedyFor (q 1000) f ∧ valueLoss f ≤ guarantee n} < 1/2 := by
  apply missing hn
  rintro D ⟨q,hq,hh,f,hf,h⟩ hd
  exact (finite_failure hn D hd q hq hh f hf).not_ge h

theorem failure :
  IsProbabilityMeasure logging ∧ covers step (Measure.dirac initial) (99/100) logging (2301/100) ∧
  family.Nonempty ∧ (∀ f ∈ family, ∀ x, f x ∈ Set.Icc 0 ((1-(99:ℝ)/100)⁻¹)) ∧
  ∀ n : ℕ, 10^15 ≤ n → guarantee n < 84 ∧
    (∀ D : Fin n → Pair, fits (99/100) family (batch D) table ∧
      ∀ f, greedyFor (table 1000) f → guarantee n < valueLoss f) ∧
    MeasurableSet (possible n) ∧
    (Measure.pi (fun _ : Fin n => logging)).real (possible n) < 1/2 := by
  refine ⟨mass.1,coverage.2,properties.1,properties.2.2.1,?_⟩
  intro n hn
  refine ⟨guarantee_small hn,fun D => ⟨empirical_path.2 _ D,fixed_failure hn⟩,
    (possible n).to_countable.measurableSet,missing hn _ ?_⟩
  rintro D ⟨q,hq,hh,f,hf,h⟩ hd
  rw [unique_path n D hd q hq hh] at hf
  exact (fixed_failure hn f hf).not_ge h
end

end BanditRLProof.DiscountedRL.CountdownFailure

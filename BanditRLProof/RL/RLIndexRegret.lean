import BanditRLProof.RL.RLIndexBounds
/-!
Agarwal et al., June 27, 2026, Section 5.1.2, pp. 65–66. Theorem 5.2 under the bounded product law.
The bound on failure is an outer measure statement for arbitrary maximizing selections.
-/

open Finset
open MeasureTheory ProbabilityTheory BanditRLProof BanditRLProof.UCB
noncomputable section
namespace BanditRLProof.RL.Exploration

/-- Joint bound with the logarithm used by the policy. -/
def indexLimit {K : ℕ} (T : ℕ) (δ : ℝ) (μ : Fin K → ℝ) :=
  2 * (K:ℝ) + min (8 * Real.sqrt ((K:ℝ) * T * logBudget K T δ)) (gapCharge T δ μ)

/-- Explicit rate with the logarithm used in the statement of Theorem 5.2. -/
def rateLimit {K : ℕ} (T : ℕ) (δ : ℝ) (μ : Fin K → ℝ) :=
  let L := Real.log (((T*K:ℕ):ℝ) / δ)
  2 * (K:ℝ) + 16 * min (Real.sqrt ((K:ℝ) * T * L))
    (∑ a ∈ univ.filter (fun a => 0 < realMeanGap μ a), L / realMeanGap μ a)

theorem bounded_gaps {K : ℕ} (ν : Kernel (Fin K) ℝ) [IsMarkovKernel ν]
    (hb : ∀ a, ∀ᵐ r ∂ν a, r ∈ Set.Icc (-1 : ℝ) 1)
    (a : Fin K) : realMeanGap (realKernelMean ν) a ≤ 2 := by
  letI : Nonempty (Fin K) := ⟨a⟩
  have h : ∀ b, |realKernelMean ν b| ≤ 1 := by
    intro b
    have hh : ∀ᵐ r ∂ν b, ‖id r‖ ≤ (1:ℝ) := by
      filter_upwards [hb b] with r hr
      rw [id_eq, Real.norm_eq_abs, abs_le]
      exact hr
    simpa [realKernelMean, Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hh
  rw [realMeanGap, sub_le_iff_le_add]
  apply ciSup_le
  intro b
  linarith [(abs_le.mp (h b)).2, (abs_le.mp (h a)).1]

theorem budget_pos {K T : ℕ} {δ : ℝ} (hK : 0 < K) (hT : K ≤ T) (hd : 0 < δ)
    (hd1 : δ < 1) : 0 < logBudget K T δ := by
  have hp : 1 ≤ ((T*K : ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (hK.trans_le hT) hK
  apply Real.log_pos
  rw [lt_div_iff₀ hd]
  linarith

theorem index_regret :
  ∀ {K T : ℕ} {δ : ℝ} (ν : Kernel (Fin K) ℝ) [IsMarkovKernel ν],
    (∀ a, ∀ᵐ r ∂ν a, r ∈ Set.Icc (-1 : ℝ) 1) →
    ∀ _hK : 0 < K, K ≤ T → 0 < δ → δ < 1 →
    ∀ (x : ArmRewardStream K → ActionTrace (Fin K)), (∀ ω, followsIndex T δ ω (x ω)) →
    armStreamMeasure ν {ω | indexLimit T δ (realKernelMean ν) <
      realKernelRegret ν (x ω) T} ≤ ENNReal.ofReal δ := by
  intro K T δ ν _ hb hK hT hd hd1 x hx
  have hL := (budget_pos hK hT hd hd1).le
  refine le_trans (measure_mono ?_) (observed_confidence ν hb hd hd1 hK T x (fun ω => (hx ω).1))
  intro ω h
  by_contra hn
  have hp : chargedPath T δ (realKernelMean ν) (x ω) := by
    refine ⟨(hx ω).1, ?_⟩
    intro t ht htT
    apply optimistic_gap ω _ _ (hx ω) t ht htT
    intro a
    have he : |realEmpiricalMean (x ω) (rewardFromArmStream x id ω) a t - realKernelMean ν a|
        < bookRadius (T*K) δ (pullCount (x ω) a t) :=
      lt_of_not_ge fun hbad => hn ⟨t, ht, htT, a, hbad⟩
    exact he.le
  rw [Set.mem_setOf_eq] at h
  apply (not_le.mpr h)
  rw [realKernelRegret, indexLimit, add_min]
  exact le_min (free_bound _ _ hT hL hp (bounded_gaps ν hb))
    (gap_bound _ _ hT hL hp (bounded_gaps ν hb))

theorem run_regret :
  ∀ {K T : ℕ} {δ : ℝ} (ν : Kernel (Fin K) ℝ) [IsMarkovKernel ν],
    (∀ a, ∀ᵐ r ∂ν a, r ∈ Set.Icc (-1 : ℝ) 1) →
    ∀ hK : 0 < K, K ≤ T → 0 < δ → δ < 1 →
    armStreamMeasure ν {ω | indexLimit T δ (realKernelMean ν) <
      realKernelRegret ν (ucbRun hK T δ ω) T} ≤ ENNReal.ofReal δ := by
  intro K T δ ν _ hb hK hT hd hd1
  exact index_regret ν hb hK hT hd hd1 (ucbRun hK T δ) (run_policy hK T δ)

theorem compare_logs {K T : ℕ} {δ : ℝ} (hm : 2 ≤ T*K) (hd : 0 < δ)
    (hd1 : δ < 1) :
    logBudget K T δ ≤ 2 * Real.log (((T*K:ℕ):ℝ) / δ) := by
  have hr : (2:ℝ) ≤ ((T*K:ℕ):ℝ) := by exact_mod_cast hm
  have hl : 2 ≤ ((T*K:ℕ):ℝ) / δ := (le_div_iff₀ hd).mpr (by linarith)
  rw [logBudget, mul_div_assoc, Real.log_mul (by norm_num) (by linarith)]
  linarith [Real.log_le_log (by norm_num) hl]

theorem rate_compare {K T : ℕ} {δ : ℝ} (μ : Fin K → ℝ) (hK : 0 < K)
    (hT : K ≤ T) (hd : 0 < δ) (hd1 : δ < 1) :
    indexLimit T δ μ ≤ rateLimit T δ μ := by
  by_cases hm : 2 ≤ T*K
  · let L := Real.log (((T*K:ℕ):ℝ) / δ)
    have hc : logBudget K T δ ≤ 2 * L := compare_logs hm hd hd1
    have hp := budget_pos hK hT hd hd1
    have hl : 0 < L := by linarith
    unfold indexLimit rateLimit
    dsimp only
    apply add_le_add_right
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 16)]
    apply min_le_min
    · have hs : Real.sqrt ((K:ℝ) * T * logBudget K T δ) ≤
          2 * Real.sqrt ((K:ℝ) * T * L) := by
        rw [Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_left (show logBudget K T δ ≤ 4 * L by linarith)
          (show 0 ≤ (K:ℝ) * T by positivity)]
      change _ ≤ 16 * Real.sqrt ((K:ℝ) * T * L)
      linarith
    · rw [gapCharge, mul_sum]
      apply sum_le_sum
      intro a ha
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by change 8 * logBudget K T δ ≤ 16 * L; linarith)
        (mem_filter.mp ha).2.le
  · have hk : K = 1 := by nlinarith
    subst K
    have hz : ∀ a : Fin 1, realMeanGap μ a = 0 := by
      intro a
      rw [realMeanGap, sub_eq_zero]
      exact le_antisymm (ciSup_le fun b => le_of_eq (congrArg μ (Subsingleton.elim b a)))
        (le_ciSup (f := μ) (by simp) a)
    simp [indexLimit, rateLimit, gapCharge, hz]
    exact Or.inr (by positivity)

theorem rate_regret :
  ∀ {K T : ℕ} {δ : ℝ} (ν : Kernel (Fin K) ℝ) [IsMarkovKernel ν],
    (∀ a, ∀ᵐ r ∂ν a, r ∈ Set.Icc (-1 : ℝ) 1) →
    ∀ _hK : 0 < K, K ≤ T → 0 < δ → δ < 1 →
    ∀ (x : ArmRewardStream K → ActionTrace (Fin K)), (∀ ω, followsIndex T δ ω (x ω)) →
    armStreamMeasure ν {ω | rateLimit T δ (realKernelMean ν) <
      realKernelRegret ν (x ω) T} ≤ ENNReal.ofReal δ := by
  intro K T δ ν _ hb hK hT hd hd1 x hx
  refine le_trans (measure_mono ?_) (index_regret ν hb hK hT hd hd1 x hx)
  intro ω h
  exact lt_of_le_of_lt (rate_compare (realKernelMean ν) hK hT hd hd1) h

end BanditRLProof.RL.Exploration

import BanditRLProof.RL.RLIndexPolicy
/-!
Agarwal et al., June 27, 2026, Section 5.1.2, p. 66. Two deterministic bounds on the same initialized trace.
The initialization cost is paid once. Zero gaps require no division.
-/

open Finset
open MeasureTheory ProbabilityTheory BanditRLProof BanditRLProof.UCB
noncomputable section
namespace BanditRLProof.RL.Exploration

/-- Initialized trace with the selected gap bounded by twice the prior-count radius. -/
def chargedPath {K : ℕ} (T : ℕ) (δ : ℝ) (μ : Fin K → ℝ) (x : ActionTrace (Fin K)) : Prop :=
  (∀ a : Fin K, x a.val = a) ∧
    ∀ t, K ≤ t → t < T →
      realMeanGap μ (x t) ≤ 2 * bookRadius (T*K) δ (pullCount x (x t) t)

/-- Logarithm for the finite family of tests. -/
def logBudget (K T : ℕ) (δ : ℝ) := Real.log (2 * ((T*K:ℕ):ℝ) / δ)

/-- Reciprocal gap contribution over strictly suboptimal arms. -/
def gapCharge {K : ℕ} (T : ℕ) (δ : ℝ) (μ : Fin K → ℝ) :=
  ∑ a ∈ univ.filter (fun a => 0 < realMeanGap μ a),
    8 * logBudget K T δ / realMeanGap μ a

theorem charge_count {B n : ℕ} {δ g : ℝ}
    (hL : 0 ≤ Real.log (2 * (B:ℝ) / δ)) (hg : 0 < g) (hn : 0 < n)
    (hw : g ≤ 2 * bookRadius B δ n) :
    (n:ℝ) ≤ 8 * Real.log (2 * (B:ℝ) / δ) / g^2 := by
  have hr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs := pow_le_pow_left₀ hg.le hw 2
  rw [bookRadius, mul_pow, Real.sq_sqrt (by positivity)] at hs
  rw [le_div_iff₀ (by positivity)]
  field_simp at hs
  linarith

theorem pulls_bound :
  ∀ {K T : ℕ} {δ : ℝ} (μ : Fin K → ℝ) (x : ActionTrace (Fin K)),
    K ≤ T → 0 ≤ logBudget K T δ → chargedPath T δ μ x →
    ∀ a, 0 < realMeanGap μ a →
    (pullCount x a T:ℝ) ≤ 1 + 8 * logBudget K T δ / (realMeanGap μ a)^2 := by
  intro K T δ μ x hT hL hx a hg
  suffices ∀ t, K ≤ t → t ≤ T → (pullCount x a t:ℝ) ≤
      1 + 8 * logBudget K T δ / (realMeanGap μ a)^2 from this T hT le_rfl
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro _
    rw [initial_count x hx.1]
    simp only [Nat.cast_one]
    exact le_add_of_nonneg_right (by positivity)
  | succ t ht ih =>
    intro htT
    by_cases h : x t = a
    · rw [pullCount_succ_of_eq _ _ _ h, Nat.cast_add, Nat.cast_one, add_comm]
      apply add_le_add_right
      have hw := hx.2 t ht htT
      rw [h] at hw
      exact charge_count hL hg (pullCount_pos_of_eq_before _ _ (a.isLt.trans_le ht) (hx.1 a)) hw
    · rw [pullCount_succ_of_ne _ _ _ h]
      exact ih (by omega)

theorem gap_bound :
  ∀ {K T : ℕ} {δ : ℝ} (μ : Fin K → ℝ) (x : ActionTrace (Fin K)),
    K ≤ T → 0 ≤ logBudget K T δ → chargedPath T δ μ x →
    (∀ a, realMeanGap μ a ≤ 2) →
    realMeanRegret μ x T ≤ 2 * K + gapCharge T δ μ := by
  intro K T δ μ x hT hL hx hb
  have ht := pulls_bound μ x hT hL hx
  have he : 2 * (K:ℝ) = ∑ _a : Fin K, (2:ℝ) := by simp [mul_comm]
  rw [realMeanRegret_eq_sum_gap_mul_pullCount, he, gapCharge, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro a _
  by_cases hg : 0 < realMeanGap μ a
  · rw [if_pos hg]
    refine (mul_le_mul_of_nonneg_left (ht a hg) hg.le).trans ?_
    rw [mul_add, mul_one, show realMeanGap μ a *
      (8 * logBudget K T δ / realMeanGap μ a ^ 2) =
      8 * logBudget K T δ / realMeanGap μ a by field_simp]
    exact add_le_add_left (hb a) _
  · rw [if_neg hg, add_zero]
    exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hg)
      (Nat.cast_nonneg _)).trans (by norm_num)

theorem width_sum {K T : ℕ} {δ : ℝ} (μ : Fin K → ℝ) (x : ActionTrace (Fin K))
    (hT : K ≤ T) (hL : 0 ≤ logBudget K T δ) (hx : chargedPath T δ μ x) :
    (∑ t ∈ Ico K T, realMeanGap μ (x t)) ≤ 8 * Real.sqrt ((K:ℝ) * T * logBudget K T δ) := by
  let L := logBudget K T δ
  have hl : 0 ≤ L := hL
  calc
    _ ≤ 2 * Real.sqrt (2*L) * postSum x T := by
      rw [postSum, mul_sum]
      apply sum_le_sum
      intro t ht
      apply (hx.2 t (mem_Ico.mp ht).1 (mem_Ico.mp ht).2).trans
      change 2 * Real.sqrt (2 * L / (pullCount x (x t) t:ℝ)) ≤ _
      rw [Real.sqrt_div (by positivity), countWeight]
      exact le_of_eq (by ring)
    _ ≤ 2 * Real.sqrt (2*L) * (2 * Real.sqrt ((K:ℝ) * T)) := by
      exact mul_le_mul_of_nonneg_left (post_bound x hT hx.1) (by positivity)
    _ ≤ _ := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
        Real.sqrt_mul (by positivity : 0 ≤ (K:ℝ) * T)]
      have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
      change _ ≤ 8 * (Real.sqrt ((K:ℝ) * T) * Real.sqrt L)
      nlinarith only [mul_le_mul_of_nonneg_right h2
        (show 0 ≤ Real.sqrt L * Real.sqrt ((K:ℝ) * T) by positivity)]

theorem free_bound :
  ∀ {K T : ℕ} {δ : ℝ} (μ : Fin K → ℝ) (x : ActionTrace (Fin K)),
    K ≤ T → 0 ≤ logBudget K T δ → chargedPath T δ μ x →
    (∀ a, realMeanGap μ a ≤ 2) →
    realMeanRegret μ x T ≤ 2 * K + 8 * Real.sqrt ((K:ℝ) * T * logBudget K T δ) := by
  intro K T δ μ x hT hL hx hb
  rw [realMeanRegret_eq_finset_sum_gap, ← sum_range_add_sum_Ico _ hT]
  apply add_le_add _ (width_sum μ x hT hL hx)
  exact (sum_le_sum (s := range K) (fun i _ => hb (x i))).trans (by simp [mul_comm])

end BanditRLProof.RL.Exploration

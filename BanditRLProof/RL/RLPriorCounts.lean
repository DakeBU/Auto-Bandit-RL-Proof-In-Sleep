import BanditRLProof.RL.RLPrefixConfidence
import BanditRLProof.PullCountReindex
import BanditRLProof.PullCountDecomposition
import BanditRLProof.TsallisSqrtScheduleSelfBoundingOptimization
import BanditRLProof.Algorithms.ETCTraceCountLemmas
/-!
Agarwal et al., June 27, 2026, Section 5.1.2, p. 66. The post-initialization count ends at the final count minus one.
The longer printed sum is strictly larger and remains an upper bound.
-/

open Finset
open MeasureTheory ProbabilityTheory BanditRLProof BanditRLProof.UCB
noncomputable section
namespace BanditRLProof.RL.Exploration

/-- Inverse square root cost for a prior count. -/
def countWeight (n : ℕ) : ℝ := 1 / Real.sqrt n

/-- Cost after initialization and strictly before the horizon. -/
def postSum {K : ℕ} (x : ActionTrace (Fin K)) (T : ℕ) :=
  ∑ t ∈ Ico K T, countWeight (pullCount x (x t) t)

theorem initial_count {K : ℕ} (x : ActionTrace (Fin K)) (hx : ∀ a : Fin K, x a.val = a)
    (a : Fin K) : pullCount x a K = 1 := by
  let s : ETC.Spec K := ⟨Nat.zero_lt_of_lt a.isLt, 1⟩
  rw [pullCount_eq_of_forall_lt x (ETC.exploreArm s) a K, ETC.pullCount_exploreArm_K_eq_one]
  intro t ht
  rw [show x t = (⟨t, ht⟩ : Fin K) from hx ⟨t, ht⟩]
  exact Fin.ext (Nat.mod_eq_of_lt ht).symm

theorem reindex_counts {K : ℕ} (x : ActionTrace (Fin K)) (T : ℕ) (f : ℕ → ℝ) :
    (∑ t ∈ range T, f (pullCount x (x t) t)) =
      ∑ a : Fin K, ∑ n ∈ range (pullCount x a T), f n := by
  simp_rw [← sum_selected_pullCount x _ f T]
  rw [sum_comm]
  simp

theorem post_counts :
  ∀ {K T : ℕ} (x : ActionTrace (Fin K)), K ≤ T → (∀ a : Fin K, x a.val = a) →
    postSum x T = ∑ a : Fin K, ∑ j ∈ range (pullCount x a T - 1), countWeight (j+1) := by
  intro K T x hT hx
  rw [postSum, sum_Ico_eq_sub _ hT, reindex_counts, reindex_counts, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro a _
  have h := pullCount_mono x a hT
  rw [initial_count x hx a] at h ⊢
  generalize pullCount x a T = n at *
  cases n with
  | zero => omega
  | succ n =>
    rw [sum_range_succ']
    simp

theorem extra_endpoint :
  ∀ {K T : ℕ} (x : ActionTrace (Fin K)), 0 < K → K ≤ T → (∀ a : Fin K, x a.val = a) →
    postSum x T < ∑ a : Fin K, ∑ j ∈ range (pullCount x a T), countWeight (j+1) := by
  intro K T x hK hT hx
  letI : Nonempty (Fin K) := ⟨⟨0,hK⟩⟩
  rw [post_counts x hT hx]
  apply sum_lt_sum_of_nonempty univ_nonempty
  intro a _
  have h := pullCount_mono x a hT
  rw [initial_count x hx a] at h
  generalize pullCount x a T = n at *
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.succ_sub_one, sum_range_succ]
    exact lt_add_of_pos_right _ (by unfold countWeight; positivity)

theorem sqrt_counts {K : ℕ} (x : ActionTrace (Fin K)) (T : ℕ) :
    (∑ a : Fin K, Real.sqrt (pullCount x a T)) ≤ Real.sqrt ((K:ℝ) * T) := by
  have h := Real.sum_sqrt_mul_sqrt_le (univ : Finset (Fin K))
    (fun _ => zero_le_one) (fun a => Nat.cast_nonneg (α := ℝ) (pullCount x a T))
  simpa [← Nat.cast_sum, finset_sum_pullCount_eq_time, Real.sqrt_mul] using h

theorem post_bound :
  ∀ {K T : ℕ} (x : ActionTrace (Fin K)), K ≤ T → (∀ a : Fin K, x a.val = a) →
    postSum x T ≤ 2 * Real.sqrt ((K:ℝ) * T) := by
  intro K T x hT hx
  have hK := Nat.zero_lt_of_lt (x 0).isLt
  refine (extra_endpoint x hK hT hx).le.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sqrt_counts x T) (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  exact sum_le_sum fun a _ =>
    Tsallis.sum_range_one_div_sqrt_natSucc_le_two_sqrt (pullCount x a T)

end BanditRLProof.RL.Exploration

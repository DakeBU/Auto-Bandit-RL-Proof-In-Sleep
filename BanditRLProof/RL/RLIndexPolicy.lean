import BanditRLProof.RL.RLPriorCounts
import BanditRLProof.Algorithms.UCB
/-!
Agarwal et al., June 27, 2026, Section 5.1.2, pp. 64–66. Algorithm 4 and the deterministic optimism step.
The run uses the first maximizing index. The policy predicate permits all ties.
-/

open Finset
open MeasureTheory ProbabilityTheory BanditRLProof BanditRLProof.UCB
noncomputable section
namespace BanditRLProof.RL.Exploration

/-- Initialize in order and then maximize a score based on the available prefixes. -/
def ucbStep {K : ℕ} (hK : 0 < K) (T : ℕ) (δ : ℝ) (ω : ArmRewardStream K)
    (t : ℕ) (N : Fin K → ℕ) : Fin K :=
  if ht : t < K then ⟨t, ht⟩
  else scoreArgmax hK (confidenceScore (fun a => armPrefixEmpiricalMean a (N a) ω)
    (fun a => bookRadius (T*K) δ (N a)))

/-- Counts maintained before the next decision. -/
def ucbState {K : ℕ} (hK : 0 < K) (T : ℕ) (δ : ℝ) (ω : ArmRewardStream K) :
    ℕ → Fin K → ℕ
  | 0 => fun _ => 0
  | t+1 => fun a => ucbState hK T δ ω t a +
      if ucbStep hK T δ ω t (ucbState hK T δ ω t) = a then 1 else 0

/-- Selected arm at a given time with a fixed horizon and budget. -/
def ucbRun {K : ℕ} (hK : 0 < K) (T : ℕ) (δ : ℝ) (ω : ArmRewardStream K)
    (t : ℕ) : Fin K :=
  ucbStep hK T δ ω t (ucbState hK T δ ω t)

/-- Confidence index expressed through the actually observed rewards. -/
def indexAt {K : ℕ} (T : ℕ) (δ : ℝ) (ω : ArmRewardStream K)
    (x : ActionTrace (Fin K)) (t : ℕ) :=
  confidenceScore (fun a => realEmpiricalMean x (rewardFromArmStream (fun _ => x) id ω) a t)
    (fun a => bookRadius (T*K) δ (pullCount x a t))

/-- Ordered initialization and maximizing choices up to the horizon. -/
def followsIndex {K : ℕ} (T : ℕ) (δ : ℝ) (ω : ArmRewardStream K)
    (x : ActionTrace (Fin K)) : Prop :=
  (∀ a : Fin K, x a.val = a) ∧
    ∀ t, K ≤ t → t < T → ∀ a, indexAt T δ ω x t a ≤ indexAt T δ ω x t (x t)

theorem run_counts :
  ∀ {K : ℕ} (hK : 0 < K) (T : ℕ) (δ : ℝ) (ω : ArmRewardStream K) (t : ℕ) (a : Fin K),
    ucbState hK T δ ω t a = pullCount (ucbRun hK T δ ω) a t := by
  intro K hK T δ ω t a
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [ucbState]
    dsimp only
    rw [ih, pullCount_succ]
    rfl

theorem index_prefix {K : ℕ} (T : ℕ) (δ : ℝ) (ω : ArmRewardStream K)
    (x : ActionTrace (Fin K)) (t : ℕ) :
    indexAt T δ ω x t = confidenceScore
      (fun a => armPrefixEmpiricalMean a (pullCount x a t) ω)
      (fun a => bookRadius (T*K) δ (pullCount x a t)) := by
  funext a
  unfold indexAt confidenceScore realEmpiricalMean
  dsimp only
  rw [sumRewards_rewardFromArmStream_eq_armPrefixSum (fun _ => x) id ω a t]
  rfl

theorem initial_play {K : ℕ} (hK : 0 < K) (T : ℕ) (δ : ℝ) (ω : ArmRewardStream K)
    (a : Fin K) : ucbRun hK T δ ω a.val = a := by
  simp [ucbRun, ucbStep, a.isLt]

theorem maximizing_play {K : ℕ} (hK : 0 < K) (T : ℕ) (δ : ℝ) (ω : ArmRewardStream K)
    {t : ℕ} (ht : K ≤ t) :
    ucbRun hK T δ ω t = scoreArgmax hK (indexAt T δ ω (ucbRun hK T δ ω) t) := by
  rw [index_prefix]
  conv_lhs => unfold ucbRun
  rw [ucbStep, dif_neg (not_lt.mpr ht)]
  simp_rw [run_counts hK T δ ω t]

theorem run_policy :
  ∀ {K : ℕ} (hK : 0 < K) (T : ℕ) (δ : ℝ) (ω : ArmRewardStream K),
    followsIndex T δ ω (ucbRun hK T δ ω) := by
  intro K hK T δ ω
  refine ⟨initial_play hK T δ ω, ?_⟩
  intro t ht _ a
  rw [maximizing_play hK T δ ω ht]
  exact scoreArgmax_spec _ _ _

theorem optimistic_gap :
  ∀ {K T : ℕ} {δ : ℝ} (ω : ArmRewardStream K) (x : ActionTrace (Fin K))
    (μ : Fin K → ℝ), followsIndex T δ ω x →
    ∀ t, K ≤ t → t < T →
    (∀ a, |realEmpiricalMean x (rewardFromArmStream (fun _ => x) id ω) a t - μ a| ≤
      bookRadius (T*K) δ (pullCount x a t)) →
    realMeanGap μ (x t) ≤ 2 * bookRadius (T*K) δ (pullCount x (x t) t) := by
  intro K T δ ω x μ hx t ht hT he
  letI : Nonempty (Fin K) := ⟨x t⟩
  unfold realMeanGap
  rw [sub_le_iff_le_add]
  apply ciSup_le
  intro a
  rw [← sub_le_iff_le_add]
  exact meanGap_le_two_radius_of_confidenceScore_max μ
    (fun b => realEmpiricalMean x (rewardFromArmStream (fun _ => x) id ω) b t)
    (fun b => bookRadius (T*K) δ (pullCount x b t)) a (x t)
    (by simp only [confidenceScore]; linarith [(abs_le.mp (he a)).1])
    (by linarith [(abs_le.mp (he (x t))).2])
    (hx.2 t ht hT a)

end BanditRLProof.RL.Exploration

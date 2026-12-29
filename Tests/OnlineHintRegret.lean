import BanditRLProof.OnlineHintRegret
import Tests.OnlineSignedStep
import Tests.OnlineHintRound

namespace Tests.OnlineHintRegretCanary

open BanditRL.OnlineBregman BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader
open Finset
open BanditRL.OnlineConvex
open Tests.OnlineHintPathCanary Tests.OnlineHintRoundCanary

open Tests.OnlineSignedStepCanary

local notation "Fq" => (fun x : ℝ => x ^ 2 / 2)
local notation "RayX" => (fun t : ℕ => ite (t = 1) (-4:ℝ) (0))
local notation "RayG" => (fun t : ℕ => ite (t = 0) (1:ℝ) (-1))
local notation "RayB" => (fun t : ℕ => ite (t = 1) (3:ℝ) (0))
local notation "RayL" => (fun (t : ℕ) (x : ℝ) => RayG t * x)

theorem constant_total :
    ∑ t ∈ range 2, (RayL t (RayX t) - RayL t 0) ≤ 4 := by
  have q := (hinted_regret line_model (by simp) two_steps (by norm_num)
    (fun _ _ => zero_lt_one) RayL (fun t _ => supporting t) (Set.mem_univ 0)).2.1 1
    zero_lt_one (fun _ _ => rfl)
  rw [explicit_losses.2, divergence_self, zero_div, zero_add] at q
  exact q

theorem decreasing_total :
    ∑ t ∈ range 2, (RayL t (RayX t) - RayL t 0) ≤ 12 := by
  have q := (hinted_regret line_model (by simp) two_steps (by norm_num)
    (fun _ _ => zero_lt_one) RayL (fun t _ => supporting t) (Set.mem_univ 0)).1
    (fun _ _ => le_rfl)
  rw [explicit_losses.2, div_one] at q
  refine q.trans ?_
  have h : (range 2).sup' (by decide) (fun t => divergence Fq 0 (RayX t)) ≤ 8 := by
    apply Finset.sup'_le
    intro i hi
    have hi' := Finset.mem_range.mp hi
    interval_cases i <;> norm_num [euclidean_gap]
  linarith only [h]

local notation "SmallX" => (fun t : ℕ => ite (t = 2) (-2:ℝ) (RayX t))
local notation "SmallRate" => (fun t : ℕ => ite (t = 0) (1:ℝ) (1/2))

theorem varying_path :
    hintedPath Fq Set.univ 0 SmallRate RayG RayB SmallX 2 := by
  refine ⟨by simp, by simp, by simp, ?_⟩
  intro i hi
  refine ⟨Set.mem_univ _, ?_⟩
  interval_cases i
  · have q := line_update 0 1 (1 - 0 + 3)
    norm_num at q ⊢
    exact q
  · have q := line_update (-4) (1/2) (-1 - 3 + 0)
    norm_num at q ⊢
    exact q

theorem varying_total :
    ∑ t ∈ range 2, (RayL t (SmallX t) - RayL t 0) ≤ 16 := by
  have hs (t : ℕ) (ht : t < 2) :
      RayG t ∈ SourceSubdifferential (restrictedPenalty Set.univ (RayL t)) (SmallX t) := by
    have he : SmallX t = RayX t := if_neg (by omega)
    rw [he]
    exact supporting t
  have q := (hinted_regret line_model (by simp) varying_path (by norm_num)
    (fun i hi => by interval_cases i <;> norm_num) RayL hs (Set.mem_univ 0)).1
    (by
      intro i hi
      have e : i = 0 := by omega
      subst i
      norm_num)
  have h : (range 2).sup' (by decide) (fun t => divergence Fq 0 (SmallX t)) ≤ 8 := by
    apply Finset.sup'_le
    intro i hi
    have hi' := Finset.mem_range.mp hi
    interval_cases i <;> norm_num [euclidean_gap]
  have cancel :
      ∑ t ∈ range 2, (inner ℝ (RayG t-RayB t) (SmallX t-SmallX (t+1)) -
        1/(SmallRate t) * divergence Fq (SmallX (t+1)) (SmallX t)) = 0 := by
    norm_num [Finset.sum_range_succ, euclidean_gap, real_pair]
  rw [cancel, add_zero, if_neg (by decide : (2:ℕ)-1 ≠ 0)] at q
  refine q.trans ?_
  linarith only [h]

end Tests.OnlineHintRegretCanary

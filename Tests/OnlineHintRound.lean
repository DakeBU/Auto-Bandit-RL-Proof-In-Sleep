import BanditRLProof.OnlineHintRound
import Tests.OnlineSignedStep
import Tests.OnlineHintPath

namespace Tests.OnlineHintRoundCanary

open BanditRL.OnlineBregman BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader
open Finset
open BanditRL.OnlineConvex
open Tests.OnlineHintPathCanary

open Tests.OnlineSignedStepCanary

local notation "Fq" => (fun x : ℝ => x ^ 2 / 2)
local notation "RayX" => (fun t : ℕ => ite (t = 1) (-4:ℝ) (0))
local notation "RayG" => (fun t : ℕ => ite (t = 0) (1:ℝ) (-1))
local notation "RayB" => (fun t : ℕ => ite (t = 1) (3:ℝ) (0))
local notation "RayL" => (fun (t : ℕ) (x : ℝ) => RayG t * x)

theorem supporting (t : ℕ) :
    RayG t ∈ SourceSubdifferential (restrictedPenalty Set.univ (RayL t)) (RayX t) := by
  intro y
  rw [restricted_eq _ _ (Set.mem_univ _), restricted_eq _ _ (Set.mem_univ y),
    ← EReal.coe_add, EReal.coe_le_coe_iff, real_pair]
  exact le_of_eq (by ring)

theorem first_charge :
    inner ℝ (RayG 0 - RayB 0) (RayX 0 - RayX 1) - divergence Fq (RayX 1) (RayX 0) ≤
      (1:ℝ)/2 := by
  have q := (hinted_charge line_model (by simp) two_steps (t:=0) (by norm_num) zero_lt_one).1
  simp only [euclidean_dual] at q
  norm_num [max_def] at q ⊢
  exact q

theorem hint_correction :
    RayL 0 (RayX 0) - RayL 0 0 + (inner ℝ (RayB 1) (RayX 1 - 0) - inner ℝ (RayB 0) (RayX 0 - 0)) ≤
      (divergence Fq 0 (RayX 0) - divergence Fq 0 (RayX 1)) * (1:ℝ)⁻¹ +
      (inner ℝ (RayG 0-RayB 0) (RayX 0-RayX 1) - 1/1 * divergence Fq (RayX 1) (RayX 0)) :=
  hinted_round convex_univ (Set.mem_univ _) (Set.mem_univ _) (square_smooth _) (square_smooth _)
    zero_lt_one (supporting 0) (two_steps.2.2.2 0 (by norm_num)).2 (Set.mem_univ 0)

theorem explicit_losses :
    ∑ t ∈ range 2, (RayL t (RayX t) - RayL t 0) = 4 ∧
    ∑ t ∈ range 2, (inner ℝ (RayG t-RayB t) (RayX t-RayX (t+1)) -
      1/1 * divergence Fq (RayX (t+1)) (RayX t)) = 4 := by
  norm_num [Finset.sum_range_succ, euclidean_gap, real_pair]

end Tests.OnlineHintRoundCanary

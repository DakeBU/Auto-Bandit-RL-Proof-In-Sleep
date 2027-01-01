import BanditRLProof.OnlineEnsembleSplit
import Tests.OnlineEnsembleSupport
import Tests.OnlineEnsembleFeedback

namespace Tests.OnlineEnsembleSplitCanary

open Finset BanditRL.OnlineConvex BanditRL.OnlineEnsemble
open scoped NNReal
open Tests.OnlineEnsembleSupportCanary
open Tests.OnlineEnsembleFeedbackCanary

local notation "PairVote" => (fun _ : Fin 2 => (1/2:ℝ))
local notation "PairActions" => (![-2,2] : Fin 2 → ℝ)
local notation "AbsBill" => (fun z : ℝ => ((|z| : ℝ) : EReal))

theorem pair_decompose (T : ℕ) :
    (∑ _t ∈ range T, inner ℝ (-1:ℝ) (0 - (-1:ℝ))) =
      (∑ _t ∈ range T, inner ℝ (-1:ℝ) (0 - PairActions 1)) +
      (∑ _t ∈ range T, inner ℝ (-1:ℝ) (PairActions 1 - (-1))) :=
  ensemble_split (fun _ => 0) (fun _ => PairActions) (fun _ => -1) 1 (-1)

theorem pair_right_piece : inner ℝ (-1:ℝ) (PairActions 1 - (-1)) = -3 := by
  norm_num [show ∀ a b : ℝ, inner ℝ a b = a * b from fun a b => RCLike.inner_apply' a b]

theorem pair_cancellation :
    inner ℝ (-1:ℝ) (ensembleMix PairVote PairActions - (-1)) = 2 + (-3:ℝ) := by
  have h := ensemble_identity (T := 1) (fun _ => PairVote) (fun _ => PairActions)
    (fun _ => -1) 1 (-1)
  simpa only [sum_range_one, two_points_bill, two_points_fee, zero_sub, neg_neg, pair_right_piece] using h

theorem pair_kink_support : (-1:ℝ) ∈ SourceSubdifferential AbsBill (ensembleMix PairVote PairActions) := by
  rw [two_points_mid]
  exact kink_left

theorem pair_kink_transfer :
    (AbsBill (ensembleMix PairVote PairActions)).toReal - (AbsBill (-1)).toReal ≤ 2 + (-3:ℝ) := by
  have h := ensemble_transfer (T := 1) (fun _ => PairVote) (fun _ => PairActions)
    (fun _ => -1) (fun _ => AbsBill) 1 (-1)
    (fun _ _ => kink_finite) (fun _ _ => pair_kink_support)
  simpa only [sum_range_one, two_points_bill, two_points_fee, zero_sub, neg_neg, pair_right_piece] using h

theorem pair_zero_rounds (f : ℕ → ℝ → EReal) :
    (∑ t ∈ range 0, ((f t (ensembleMix PairVote PairActions)).toReal - (f t 1).toReal)) ≤
      (∑ _t ∈ range 0, ((∑ i, ensembleCharge 0 PairActions i * PairVote i) -
        ensembleCharge 0 PairActions 1)) +
      (∑ _t ∈ range 0, inner ℝ (0:ℝ) (PairActions 1 - 1)) :=
  ensemble_transfer (fun _ => PairVote) (fun _ => PairActions) (fun _ => 0) f 1 1
    (fun _ ht => False.elim (Nat.not_lt_zero _ ht)) (fun _ ht => False.elim (Nat.not_lt_zero _ ht))

end Tests.OnlineEnsembleSplitCanary

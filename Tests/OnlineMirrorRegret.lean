import BanditRLProof.OnlineMirrorRegret

open BanditRL.OnlineBregman BanditRL.OnlinePrescientBregman
open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader
open Finset Filter
open scoped Topology
open BanditRL.OnlineConvex

namespace Tests.OnlineMirrorRegretCanary

theorem first_only (a : ℕ → ℝ) (h : 0 ≤ a 1) :
    (∑ t ∈ range 1, (a t - a (t+1)) * (3:ℝ)) ≤ a 0 * 3 := by
  have hh := mirror_weighted_sum a (fun _ => 3) (fun t => (a t - a (t+1)) * 3)
    (fun _ => 0) (a 0) 1 Nat.one_pos (by simp) (by simp)
    (fun t ht => by rw [show t = 0 by omega]) h (by simp)
  simpa using hh

theorem no_rounds (a c r : ℕ → ℝ) (h : 0 ≤ a 0) :
    ∑ t ∈ range 0, c t ≤ a 0 * (1:ℝ) + ∑ t ∈ range 0, r t :=
  mirror_constant_sum a c r 1 0 zero_le_one h (by simp)

end Tests.OnlineMirrorRegretCanary

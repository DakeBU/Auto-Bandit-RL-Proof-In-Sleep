import BanditRLProof.OnlineStrongGap

open BanditRL.OnlineBregman BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader
open BanditRL.OnlineConvex

namespace Tests.OnlineStrongGapCanary

theorem rescaled_gap (ψ : ℝ → ℝ) (hd : DifferentiableAt ℝ ψ 0)
    (hs : ∀ x y : ℝ, ∀ a : ℝ, 0 < a → a < 1 →
      ψ (a • x + (1-a) • y) ≤ a * ψ x + (1-a) * ψ y - (2:ℝ)/2 * a * (1-a) * (3*‖x-y‖)^2) :
    9 ≤ divergence ψ 1 0 := by
  have hp : normLaw (fun z : ℝ => 3*‖z‖) := by
    refine ⟨fun z => by positivity,fun z => by simp,?_,?_⟩
    · intro t z
      change 3 * ‖t • z‖ = |t| * (3*‖z‖)
      rw [norm_smul,Real.norm_eq_abs]
      ring
    · intro z w
      linarith [norm_add_le z w]
  have h := (strong_gap hp ψ Set.univ 2 (by norm_num) convex_univ
    (fun x _ y _ => hs x y)).2 1 (Set.mem_univ _) 0 (Set.mem_univ _) hd
  norm_num at h
  exact h

theorem empty_strong :
    StrictConvexOn ℝ (∅ : Set ℝ) (fun x => x) := by
  have hp : normLaw (fun z : ℝ => ‖z‖) :=
    ⟨norm_nonneg,fun _ => norm_eq_zero,fun t z => norm_smul t z,norm_add_le⟩
  exact chord_strong hp one_pos convex_empty (fun _ hx => False.elim hx)

end Tests.OnlineStrongGapCanary

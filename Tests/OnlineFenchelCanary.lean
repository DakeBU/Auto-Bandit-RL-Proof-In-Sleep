import BanditRLProof.OnlineFenchel

open BanditRL.OnlineConvex
namespace Tests.OnlineFenchel
noncomputable section

private theorem scalar_pairing (x y : ℝ) : inner ℝ x y = y * x := rfl

private def cost := extendedIndicator ({-1} : Set ℝ)

private theorem hp : SourceProper cost :=
  (sourceProper_indicator_iff _).mpr (Set.singleton_nonempty _)

private theorem hc : SourceClosed cost :=
  (sourceClosed_indicator_iff _).mpr isClosed_singleton

private theorem hv : IsConvexExtended cost :=
  (convex_indicator_iff _).mpr (convex_singleton _)

-- The domain has empty interior. At 1, separation must recover an infinite value.
example : fenchelConjugate (fenchelConjugate cost) 1 = ⊤ := by
  rw [fenchel_biconjugate cost hp hc hv]
  norm_num [cost, extendedIndicator]

example : fenchelConjugate (fenchelConjugate cost) (-1) = 0 := by
  rw [fenchel_biconjugate cost hp hc hv]
  simp [cost, extendedIndicator]

-- One unit gradient lands at -1, and the prediction -2 yields positive reward.
example : ∀ u : ℝ, ((-2 - u : ℝ) : EReal) ≤ fenchelConjugate cost u := by
  have h := regret_reward_iff cost hp hc hv (fun _ => -2) (fun _ => 1) 1
  simpa [Finset.sum_range_one, scalar_pairing] using
    h.mp (by norm_num [Finset.sum_range_one, scalar_pairing, cost, extendedIndicator])

-- A positive prediction flips the reward sign at the same feasible point.
example : ¬ ∀ u : ℝ, ((1 - u : ℝ) : EReal) ≤ fenchelConjugate cost u := by
  intro h
  have bad := (regret_reward_iff cost hp hc hv (fun _ => 1) (fun _ => 1) 1).mpr
    (by simpa [Finset.sum_range_one, scalar_pairing] using h)
  norm_num [Finset.sum_range_one, scalar_pairing, cost, extendedIndicator] at bad
  exact not_le_of_gt zero_lt_one bad

-- The empty prefix lands at zero, outside the effective domain.
example : ¬ ∀ u : ℝ, 0 ≤ fenchelConjugate cost u := by
  intro h
  have bad := (regret_reward_iff cost hp hc hv (fun _ => 4) (fun _ => 2) 0).mpr
    (by simpa using h)
  norm_num [cost, extendedIndicator] at bad

#print axioms BanditRL.OnlineConvex.fenchel_biconjugate
#print axioms BanditRL.OnlineConvex.regret_reward_iff

end
end Tests.OnlineFenchel

import BanditRLProof

open BanditRL.OnlineKT
namespace Tests.OnlineKTWealthCanary

-- The unused suffix deliberately violates the coin bound.
private noncomputable def coins (i : ℕ) : ℝ := if i = 0 then 1/2 else if i = 1 then -1 else 7

example :
    ktPrefix coins 2 = -1/2 ∧ ktWealth 2 coins 2 = 3/2 ∧
    ktPotential 2 2 (-1/2) ≤ 3/2 ∧
    2 * Real.exp (1/16 - Real.log 2 / 2 - 1) ≤ ktPotential 2 2 (-1/2) := by
  have hc : ∀ i < 2, |coins i| ≤ 1 := by
    intro i hi
    interval_cases i <;> norm_num [coins]
  have hp : ktPrefix coins 2 = -1/2 := by
    norm_num [ktPrefix, Finset.sum_range_succ, coins]
  have hw : ktWealth 2 coins 2 = 3/2 := by
    norm_num [ktWealth, ktPrefix, Finset.sum_range_succ, coins]
  have h := ktWealth_two_step 2 (by norm_num) coins 2 (by decide) hc
  rw [hp, hw] at h
  exact ⟨hp, hw, h.1, by norm_num at h ⊢; exact h.2⟩

-- Both zero-mass boundaries must work without an interiority hypothesis.
example (s : ℝ) (hs : s = -1 ∨ s = 1) :
    ktPrefix (fun _ => s) 2 = 2*s ∧ ktWealth 1 (fun _ => s) 2 = 3/2 ∧
    ktPotential 1 2 (2*s) = 3/2 ∧
    Real.exp (-(Real.log 2)/2) ≤ ktPotential 1 2 (2*s) := by
  have hc : ∀ _i : ℕ, _i < 2 → |s| ≤ 1 := by
    rcases hs with rfl | rfl <;> norm_num
  have hp : ktPrefix (fun _ => s) 2 = 2*s := by
    simp [ktPrefix, two_mul]
  have hw : ktWealth 1 (fun _ => s) 2 = 3/2 := by
    rcases hs with rfl | rfl <;> norm_num [ktWealth, ktPrefix, Finset.sum_range_succ]
  have first := ktPotential_endpoint 1 1 (by decide) 0 s (by norm_num) hs
  have second := ktPotential_endpoint 1 2 (by decide) s s (by norm_num; exact hc 0 (by decide)) hs
  have h := (ktWealth_two_step 1 (by norm_num) (fun _ => s) 2 (by decide) hc).2
  rw [hp] at h
  refine ⟨hp, hw, ?_, ?_⟩
  · rw [two_mul, second]
    simp only [zero_add] at first
    rw [first, ktPotential_initial]
    rcases hs with rfl | rfl <;> norm_num
  · have he : (2*s)^2 / (2 * (2 : ℕ)) - Real.log (2 : ℕ) / 2 - 1 =
        -(Real.log 2)/2 := by
      rcases hs with rfl | rfl <;> push_cast <;> ring
    rwa [one_mul, he] at h

end Tests.OnlineKTWealthCanary

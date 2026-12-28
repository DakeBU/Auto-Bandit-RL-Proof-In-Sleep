import BanditRLProof.OnlineCoinLower
import BanditRLProof.OnlineOrigin
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.8, p. 57.
Feed the learner the negatives of the past outcomes before converting its action into a fraction.
-/

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine BanditRL.OnlineOrigin
open BanditRL.OnlineKT BanditRL.OnlineExperts
noncomputable section
namespace BanditRL.OnlineLower

def reversedFraction (A : LinearPolicy (E := ℝ)) : Bettor :=
  fun ε t h => originFraction A ε t (fun i => -h i)

theorem real_regret_sum (A : LinearPolicy (E := ℝ)) (g : ℕ → ℝ) (u : ℝ) (n : ℕ) :
    linearCost A g u n = ∑ t ∈ range n, g t * (linearRun A g t - u) := by
  rw [signed_regret, null_cost]
  simp only [show ∀ a b : ℝ, inner ℝ a b = b * a from fun _ _ => rfl,
    mul_sub, sum_sub_distrib, mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intros <;> exact mul_comm _ _

theorem reverse_legal (T : ℕ) (L : ℝ) (hL : 0 ≤ L) (c : ℕ → ℝ) (hc : ∀ i < T, c i = -L ∨ c i = L) :
    ∀ i < T, ‖(-c) i‖ = L := by
  intro i hi
  rw [Pi.neg_apply,norm_neg,Real.norm_eq_abs]
  rcases hc i hi with e | e <;> simp [e,abs_of_nonneg hL]

theorem reverse_fraction (A : LinearPolicy (E := ℝ)) (T : ℕ) (L ε : ℝ) (hL : 0 < L)
    (safe : ∀ g : ℕ → ℝ, (∀ i < T, ‖g i‖ ≤ L) → linearCost A g 0 T ≤ ε)
    (c : ℕ → ℝ) (hc : ∀ i < T, c i = -L ∨ c i = L) (t : ℕ) (ht : t < T) :
    linearRun A (-c) t =
      (ε - linearCost A (-c) 0 t) * reversedFraction A ε t (fun j => c j.val) ∧
    |reversedFraction A ε t (fun j => c j.val)| ≤ 1/L := by
  obtain ⟨ha,hb⟩ := terminal_fraction A T L hL ε safe (-c) t ht
    (fun i hi => (reverse_legal T L hL.le c hc i (hi.trans ht)).le)
  rw [Real.norm_eq_abs] at hb
  exact ⟨ha,hb⟩

end BanditRL.OnlineLower

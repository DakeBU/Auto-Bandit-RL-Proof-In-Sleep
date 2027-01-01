import BanditRLProof.RL.StationaryValues
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Choose a positive profile with a constant shift for the reflecting end. Compute the discount gap exactly.
-/

open Finset
noncomputable section
namespace BanditRLProof.PolicyGradient

def chainDiscount (H : ℕ) : ℝ :=
  (H : ℝ) / ((H : ℝ) + 1)

def chainWeight (H i : ℕ) : ℝ :=
  2 * (H : ℝ) + 3^i

theorem chain_discount_range (H : ℕ) :
    0 ≤ chainDiscount H ∧ chainDiscount H < 1 := by
  unfold chainDiscount
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem chain_discount_cost (H : ℕ) :
    (1 - chainDiscount H) * ((H:ℝ) + 1) = 1 := by
  unfold chainDiscount
  field_simp
  ring

theorem chain_weight_positive (H i : ℕ) :
    0 < chainWeight H i := by
  unfold chainWeight
  positivity

end BanditRLProof.PolicyGradient

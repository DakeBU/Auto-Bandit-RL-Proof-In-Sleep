import BanditRLProof.RL.BarrierAscent
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–123.
The gradient size is Euclidean over the whole table. A nonnegative advantage yields an action floor for positive penalty weight. The scaled advantage bound also covers zero penalty.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

def tableMagnitude {S A : Type*} [Fintype S] [Fintype A] (g : S → A → ℝ) : ℝ :=
  Real.sqrt (∑ s, ∑ a, (g s a)^2)

theorem table_coordinate_le {S A : Type*} [Fintype S] [Fintype A] (g : S → A → ℝ)
    (s : S) (a : A) :
    |g s a| ≤ tableMagnitude g := by
  rw [tableMagnitude, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  refine (Finset.single_le_sum (f := fun b => (g s b)^2)
    (fun i _ => sq_nonneg _) (mem_univ a)).trans ?_
  exact Finset.single_le_sum (f := fun t => ∑ b, (g t b)^2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (mem_univ s)

theorem barrier_probability_floor (q w p B u : ℝ) (hq : 0 < q) (hw : 0 ≤ w)
    (hp : 0 ≤ p) (hb : 0 ≤ B) (hg : w*(p*B) + q*(u-p) ≤ q*u/2) :
    u/2 ≤ p := by
  apply le_of_mul_le_mul_left _ hq
  linarith [mul_nonneg hw (mul_nonneg hp hb)]

theorem barrier_scaled_gap (q w p B u m : ℝ) (hq : 0 ≤ q) (hp : 0 < p)
    (hm : 0 ≤ m) (hw : m ≤ w) (hu : 0 ≤ u) (hg : w*(p*B) + q*(u-p) ≤ q*u/2) :
    m * B ≤ 2*q := by
  rcases le_total B 0 with hB | hB
  · exact (mul_nonpos_of_nonneg_of_nonpos hm hB).trans (by positivity)
  refine (mul_le_mul_of_nonneg_right hw hB).trans ?_
  apply le_of_mul_le_mul_left _ hp
  rcases hq.eq_or_lt with h | h
  · subst q
    linarith
  · have floor := barrier_probability_floor q w p B u h (hm.trans hw) hp.le hB hg
    have hl := mul_le_mul_of_nonneg_left floor hq
    linarith [mul_nonneg hq hu]

end BanditRLProof.PolicyGradient

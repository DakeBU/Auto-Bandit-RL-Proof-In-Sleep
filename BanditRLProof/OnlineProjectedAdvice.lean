import BanditRLProof.OnlineGradientDescentSource
import BanditRLProof.OnlineEnsembleSplit
import BanditRLProof.OnlineScaledTuning
import Mathlib.Tactic

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, pp. 89-90.
Identify a projected trajectory with linear gradient descent and bound its comparison cost.
-/

open Finset BanditRL.OnlineConvex BanditRL.OnlineGradientDescent
open BanditRL.OnlineGamma BanditRL.OnlineEntropy
open scoped NNReal

noncomputable section

namespace BanditRL.OnlineEnsemble

def projectedAdvice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (V : Domain E) (η : ℝ) (g y : ℕ → E) (T : ℕ) : Prop :=
  y 0 = 0 ∧ ∀ t < T, y (t+1) = project V (y t - η • g t)

theorem advice_iterate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : ℕ} {V : Domain E} {η : ℝ} {g y : ℕ → E} (h : projectedAdvice V η g y T)
    (t : ℕ) (ht : t ≤ T) :
    y t = iterate V η (fun s z => inner ℝ (g s) z) 0 t := by
  induction t with
  | zero => exact h.1
  | succ t ih =>
    rw [h.2 t ht, ih (Nat.le_of_lt ht), iterate, step, OnlineGradientDescentSource.gradient_linear]

theorem advice_feasible {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : ℕ} {V : Domain E} {η D : ℝ} {g y : ℕ → E} (h : projectedAdvice V η g y T)
    (hD : 0 ≤ D) (hv : V.carrier = Metric.closedBall 0 D) (t : ℕ) (ht : t ≤ T) :
    ‖y t‖ ≤ D := by
  have hz : (0:E) ∈ V.carrier := by
    rw [hv]
    exact Metric.mem_closedBall_self hD
  have hmem := iterate_mem V η (fun s z => inner ℝ (g s) z) 0 hz t
  rw [← advice_iterate h t ht, hv, Metric.mem_closedBall, dist_zero_right] at hmem
  exact hmem

theorem advice_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : ℕ} (hT : 0 < T) {V : Domain E} {D L : ℝ} {g y : ℕ → E}
    (hD : 0 < D) (hL : 0 < L) (hv : V.carrier = Metric.closedBall 0 D)
    (h : projectedAdvice V (D / (L * Real.sqrt T)) g y T)
    (hg : ∀ t < T, ‖g t‖ ≤ L) (u : E) (hu : ‖u‖ ≤ D) :
    (∑ t ∈ range T, inner ℝ (g t) (y t - u)) ≤ D * L * Real.sqrt T := by
  have hz : (0:E) ∈ V.carrier := by
    rw [hv]
    exact Metric.mem_closedBall_self hD.le
  have hu' : u ∈ V.carrier := by rwa [hv,Metric.mem_closedBall,dist_zero_right]
  have hr := OnlineGradientDescentSource.equation_2_1_distance V
    (fun t z => inner ℝ (g t) z) 0 hz T hT D L hD hL
    (fun t _ => OnlineGradientDescentSource.regular_to_feasible V _
      (OnlineGradientDescentSource.linear_regular V (g t)))
    u hu' (by simpa using hu)
    (fun t ht => by rw [OnlineGradientDescentSource.gradient_linear]; exact hg t ht)
  refine le_trans (le_of_eq ?_) hr
  unfold regret
  apply sum_congr rfl
  intro t ht
  rw [advice_iterate h t (mem_range.mp ht).le,inner_sub_right]

end BanditRL.OnlineEnsemble

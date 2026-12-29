import BanditRLProof.OnlinePowerRegret
import Mathlib.Analysis.MeanInequalitiesPow
/-!
Orabona v10, Section 7.7 on printed page 117.
The corrected parameter uses the square root of the exponent. The printed choice fails on the existing two-column example.
-/

open Finset
open scoped InnerProductSpace
noncomputable section
namespace BanditRL.OnlineLearning.GroupNorm

/-- Sum of the norms of the comparator columns. -/
def columnSum {I E : Type*} [Fintype I] [NormedAddCommGroup E] (U : I → E) :=
  ∑ i, ‖U i‖

theorem block_sum_le {I E : Type*} [Fintype I] [NormedAddCommGroup E] {p : ℝ}
    (hp : 1 ≤ p) (U : I → E) : blockSize p U ≤ columnSum U := by
  classical
  have h0 : 0 < p := by linarith
  have hsum (s : Finset I) : (∑ i ∈ s, ‖U i‖ ^ p) ≤ (∑ i ∈ s, ‖U i‖) ^ p := by
    induction s using Finset.induction_on with
    | empty => simp [Real.zero_rpow h0.ne']
    | @insert i s hi ih =>
      rw [sum_insert hi,sum_insert hi]
      exact le_trans (add_le_add le_rfl ih)
        (Real.add_rpow_le_rpow_add (norm_nonneg _) (by positivity) hp)
  simp only [blockSize,grouped,powerSize,abs_norm,columnSum]
  refine (Real.rpow_le_rpow (by positivity) (hsum univ) (by positivity : 0 ≤ 1/p)).trans ?_
  rw [one_div,Real.rpow_rpow_inv (by positivity) h0.ne']

theorem block_uniform {n : ℕ} {E : Type*} [NormedAddCommGroup E] {q L : ℝ}
    (hq : 0 < q) (hL : 0 ≤ L) (Z : Fin n → E) (hz : ∀ i, ‖Z i‖ ≤ L) :
    (blockSize q Z)^2 ≤ L^2 * ((n:ℝ) ^ (1/q))^2 := by
  have ht : (∑ i, ‖Z i‖ ^ q) ≤ (n:ℝ) * L ^ q := by
    simpa using sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ =>
      Real.rpow_le_rpow (norm_nonneg _) (hz i) hq.le)
  simp only [blockSize,grouped,powerSize,abs_norm]
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  refine (Real.rpow_le_rpow (by positivity) ht (by positivity : 0 ≤ 1/q)).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity),one_div,Real.rpow_rpow_inv hL hq.ne',mul_comm]

theorem tuned_regret :
  ∀ {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ}, 2 ≤ n → 0 < L →
    ∀ (Z : ℕ → Fin n → E) (y : ℕ → ℝ) (U : Fin n → E) (T : ℕ),
      (∀ k < T, ∀ i, ‖Z k i‖ ≤ L) →
      groupGap (groupExponent n) (balancedScale n L) Z y U T ≤
        L * groupCoefficient n * ((columnSum U)^2 / 2 + 1) * Real.sqrt T := by
  intro n E _ _ L hn hL Z y U T hZ
  let q := groupExponent n
  let α := balancedScale n L
  have hq : 2 ≤ q := le_max_right _ _
  have hp : Real.HolderConjugate q.conjExponent q :=
    (Real.HolderConjugate.conjExponent (show 1 < q by linarith)).symm
  have ha : 0 < α := (balanced_identity n L hn hL).1
  have hv : (blockSize q.conjExponent U)^2 ≤ (columnSum U)^2 := by
    have hp' := (Real.holderConjugate_iff.mp hp).1.le
    exact pow_le_pow_left₀ ((block_norm hp').1 U) (block_sum_le hp' U) 2
  let M := L^2 * ((n:ℝ) ^ (1/q))^2
  have hm : 0 ≤ M := by unfold M; positivity
  have hb : ∀ k < T, (blockSize q (Z k))^2 ≤ M := fun k hk =>
    block_uniform (by linarith : 0 < q) hL.le (Z k) (hZ k hk)
  exact corrected_tuning n T L _ _ M _ hn hL hv le_rfl
    (power_maximum hp hq ha hm Z y U T hb)

end BanditRL.OnlineLearning.GroupNorm

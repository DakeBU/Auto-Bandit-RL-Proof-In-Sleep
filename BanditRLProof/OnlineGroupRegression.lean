import BanditRLProof.OnlineGroupedNorm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
/-!
Orabona v10, Algorithm 7.4 and the final tuned inequality on printed pp. 116–117.
The algorithm requires q at least two and positive scale. The counterexample uses q equal to two.
-/

open Finset
open scoped InnerProductSpace
noncomputable section
namespace BanditRL.OnlineLearning.GroupNorm

/-- Choose the zero subgradient at a tie. -/
def lossSlope (x : ℝ) : ℝ := if x < 0 then -1 else if 0 < x then 1 else 0

/-- Sum of the real inner products over columns. -/
def paired {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Z X : I → E) := ∑ i, ⟪Z i, X i⟫_ℝ

/-- Group prediction weights at zero-based date k, using the score before observing the label. -/
def groupPlay {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q α : ℝ) (k : ℕ) (θ : I → E) : I → E := by
  classical
  exact if θ = 0 then 0 else fun i =>
    (‖θ i‖ ^ (q-2) / (α * Real.sqrt ((k:ℝ)+1) *
      (∑ j, ‖θ j‖ ^ q) ^ (1-2/q))) • θ i

/-- Algorithm 7.4 score after the first k absolute-loss updates. -/
def groupScore {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q α : ℝ) (Z : ℕ → I → E) (y : ℕ → ℝ) : ℕ → I → E
  | 0 => 0
  | k+1 =>
    let θ := groupScore q α Z y k
    θ - lossSlope (paired (Z k) (groupPlay q α k θ) - y k) • Z k

/-- Total absolute loss minus that of a fixed comparator. -/
def groupGap {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q α : ℝ) (Z : ℕ → I → E) (y : ℕ → ℝ) (U : I → E) (T : ℕ) :=
  ∑ k ∈ range T, (|paired (Z k) (groupPlay q α k (groupScore q α Z y k)) - y k| -
    |paired (Z k) U - y k|)

/-- Constant input with only the first scalar column active. -/
def oneFeature (_ : ℕ) (j : Fin 2) : ℝ := if j = 0 then 1 else 0

/-- Comparator predicting eight on the single active feature. -/
def exactFit (j : Fin 2) : ℝ := if j = 0 then 8 else 0

theorem loss_tangent (x u y : ℝ) :
    |x-y| - |u-y| ≤ lossSlope (x-y) * (x-u) := by
  unfold lossSlope
  split
  next h =>
    rw [abs_of_neg h]
    linarith [neg_le_abs (u-y)]
  next h =>
    rw [abs_of_nonneg (le_of_not_gt h)]
    split
    · linarith [le_abs_self (u-y)]
    · linarith [abs_nonneg (u-y)]

theorem linear_gap :
  ∀ {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q α : ℝ) (Z : ℕ → I → E) (y : ℕ → ℝ) (U : I → E) (T : ℕ),
    groupGap q α Z y U T ≤ ∑ k ∈ range T,
      let θ := groupScore q α Z y
      paired (θ k - θ (k+1)) (groupPlay q α k (θ k) - U) := by
  intro I E _ _ _ q α Z y U T
  apply sum_le_sum
  intro k _
  let θ := groupScore q α Z y
  let X := groupPlay q α k (θ k)
  refine le_trans (loss_tangent (paired (Z k) X) (paired (Z k) U) (y k)) (le_of_eq ?_)
  have hd : θ k - θ (k+1) = lossSlope (paired (Z k) X - y k) • Z k := by
    change θ k - (θ k - _) = _
    exact sub_sub_cancel _ _
  change _ = paired (θ k - θ (k+1)) (X - U)
  rw [hd]
  simp only [paired,Pi.smul_apply,Pi.sub_apply,real_inner_smul_left,inner_sub_right,
    sum_sub_distrib,← mul_sum]
  exact mul_sub _ _ _

theorem quadratic_play {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (k : ℕ) (θ : I → E) :
    groupPlay 2 α k θ = (1 / (α * Real.sqrt ((k:ℝ)+1))) • θ := by
  classical
  unfold groupPlay
  split
  next h => simp [h]
  next _ =>
    funext i
    norm_num [Pi.smul_apply]

theorem first_pair (k : ℕ) (X : Fin 2 → ℝ) : paired (oneFeature k) X = X 0 := by
  simp [paired,Fin.sum_univ_two,oneFeature]
  simpa [real_inner_self_eq_norm_mul_norm] using real_inner_smul_right (1:ℝ) (1:ℝ) (X 0)

theorem scalar_prediction (k : ℕ) (α : ℝ) :
    paired (oneFeature k) (groupPlay 2 α k ((k:ℝ) • oneFeature k)) =
      k / (α * Real.sqrt ((k:ℝ)+1)) := by
  rw [first_pair,quadratic_play]
  simp [oneFeature,div_eq_mul_inv,mul_comm]

theorem prediction_small (k : ℕ) (hk : k < 256) :
    (k:ℝ) / (2 * Real.sqrt 2 * Real.sqrt ((k:ℝ)+1)) < 8 := by
  have h : (k:ℝ) < 256 := by exact_mod_cast hk
  have hx := Real.sq_sqrt (by positivity : 0 ≤ (k:ℝ)+1)
  have hl : 1 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  rw [div_lt_iff₀ (by positivity)]
  have hs := Real.sqrt_nonneg ((k:ℝ)+1)
  have ht : Real.sqrt ((k:ℝ)+1) ≤ 16 := by
    nlinarith [show (k:ℝ)+1 ≤ 256 by exact_mod_cast hk]
  nlinarith [mul_le_mul_of_nonneg_right ht hs,mul_le_mul_of_nonneg_right hl hs]

theorem regression_path :
  ∀ k : ℕ, k < 256 →
    let α := 2 * Real.sqrt 2
    let θ := groupScore 2 α oneFeature (fun _ => 8) k
    θ = (k:ℝ) • oneFeature k ∧
      paired (oneFeature k) (groupPlay 2 α k θ) =
        k / (α * Real.sqrt ((k:ℝ)+1)) := by
  intro k hk
  let α := 2 * Real.sqrt 2
  let θ := groupScore 2 α oneFeature (fun _ => 8)
  have hs : θ k = (k:ℝ) • oneFeature k := by
    induction k with
    | zero => simp [θ,groupScore]
    | succ k ih =>
      have h := ih (by omega)
      have he : lossSlope (paired (oneFeature k) (groupPlay 2 α k (θ k)) - 8) = -1 := by
        rw [h,scalar_prediction,lossSlope,if_pos (sub_neg.mpr (prediction_small k (by omega)))]
      change θ k - lossSlope (paired (oneFeature k) (groupPlay 2 α k (θ k)) - 8) • oneFeature k = _
      rw [he,h,neg_one_smul,sub_neg_eq_add,Nat.cast_succ,add_smul,one_smul]
      rfl
  refine ⟨hs,?_⟩
  change paired (oneFeature k) (groupPlay 2 α k (θ k)) = _
  rw [hs,scalar_prediction]

theorem root_step (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) (he : y^2 = x^2 + 1) :
    3 * Real.sqrt 2 * (x^2 / (2 * Real.sqrt 2 * y)) ≤ y^3 - x^3 := by
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hid : 2*y*(y^3-x^3)-3*x^2*(y^2-x^2) = (y-x)^2*(2*y^2+4*x*y+3*x^2) := by ring
  have ht : 3*x^2 ≤ 2*y*(y^3-x^3) := by
    rw [show y^2-x^2 = 1 by linarith] at hid
    linarith [show 0 ≤ (y-x)^2*(2*y^2+4*x*y+3*x^2) by positivity]
  linarith [mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg 2)]

theorem prediction_total (T : ℕ) :
    3 * Real.sqrt 2 * (∑ k ∈ range T,
      (k:ℝ) / (2 * Real.sqrt 2 * Real.sqrt ((k:ℝ)+1))) ≤ (Real.sqrt T)^3 := by
  rw [mul_sum]
  calc
    _ ≤ ∑ k ∈ range T, ((Real.sqrt ((k+1:ℕ):ℝ))^3 - (Real.sqrt k)^3) := by
      apply sum_le_sum
      intro k _
      have hs := root_step (Real.sqrt k) (Real.sqrt ((k:ℝ)+1))
        (by positivity) (by positivity) (by rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)])
      rw [Real.sq_sqrt (by positivity)] at hs
      push_cast
      exact hs
    _ = _ := by
      rw [sum_range_sub (fun i => (Real.sqrt (i:ℝ))^3)]
      simp

theorem log_factor :
    max (Real.sqrt (2 * Real.exp 1 * Real.log 2)) 2 = 2 := by
  apply max_eq_right
  rw [Real.sqrt_le_iff]
  exact ⟨by norm_num,by
    have he : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
    have hl : Real.log 2 ≤ 0.7 := by linarith [Real.log_two_lt_d9]
    linarith [mul_le_mul he hl (Real.log_nonneg (by norm_num)) (by norm_num)]⟩

theorem excess_gap :
    1056 < groupGap 2 (2 * Real.sqrt 2) oneFeature (fun _ => 8) exactFit 256 := by
  let f (k : ℕ) := (k:ℝ) / (2 * Real.sqrt 2 * Real.sqrt ((k:ℝ)+1))
  have hu : 3 * Real.sqrt 2 * (∑ k ∈ range 256, f k) ≤ 4096 := by
    have h := prediction_total 256
    have hs : Real.sqrt 256 = 16 := by
      rw [show (256:ℝ) = 16^2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [hs] at h
    exact h
  have hl : (7:ℝ)/5 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  have hlt : (∑ k ∈ range 256, f k) < 992 := by
    by_contra! hr
    nlinarith [mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg 2)]
  calc
    _ < ∑ k ∈ range 256, (8 - f k) := by
      rw [sum_sub_distrib]
      norm_num
      linarith
    _ ≤ _ := by
      apply sum_le_sum
      intro k hk
      rw [(regression_path k (mem_range.mp hk)).2,first_pair]
      change 8 - f k ≤ |f k - 8| - |(8:ℝ) - 8|
      rw [sub_self,abs_zero,sub_zero,← abs_sub_comm]
      exact le_abs_self _

theorem tuned_failure :
  let q := max (2 * Real.log 2) 2
  let α := q * 1 * (2:ℝ) ^ (1/q)
  let B := grouped (fun x : ℝ => |x|) (fun t => ∑ i, |t i|) exactFit
  let R := 1 * max (Real.sqrt (2 * Real.exp 1 * Real.log 2)) 2 *
    (B^2 / 2 + 1) * Real.sqrt 256
  q = 2 ∧ α = 2 * Real.sqrt 2 ∧ (∀ k j, |oneFeature k j| ≤ 1) ∧ B = 8 ∧
    R = 1056 ∧ R < groupGap q α oneFeature (fun _ => 8) exactFit 256 := by
  intro q α B R
  have hq : q = 2 := max_eq_right (by linarith [Real.log_two_lt_d9])
  have ha : α = 2 * Real.sqrt 2 := by
    unfold α
    rw [hq,mul_one,Real.sqrt_eq_rpow]
  have hb : B = 8 := by norm_num [B,grouped,exactFit,Fin.sum_univ_two]
  have hr : R = 1056 := by
    unfold R
    rw [log_factor,hb,show (256:ℝ) = 16^2 by norm_num,Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨hq,ha,?_,hb,hr,?_⟩
  · intro k j
    unfold oneFeature
    split <;> norm_num
  · rw [hr,ha,hq]
    exact excess_gap

end BanditRL.OnlineLearning.GroupNorm

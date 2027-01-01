import BanditRLProof.RL.VisitedSuccessor

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapters 1, 9 and 10, pp. 16–17, 112, 119, 127–128.
Test the discounted balance equation on the complement of a closed set to prove zero occupancy there.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace BanditRLProof.PolicyGradient

def missedRow {S : Type*} (ν : S → ℝ) (s : S) : ℝ :=
  if 0 < ν s then 0 else 1

theorem missedRow_initial {S : Type*} [Fintype S] [MeasurableSpace S]
    (μ : Measure S) (ν : S → ℝ) (hi : ∀ s, 0 < μ.real {s} → 0 < ν s) :
    primalCost μ (missedRow ν) = 0 := by
  unfold primalCost
  apply sum_eq_zero
  intro s _
  rcases (show 0 ≤ μ.real {s} from measureReal_nonneg).eq_or_lt with h | h
  · rw [← h, zero_mul]
  · simp [missedRow, hi s h]

theorem missedRow_transition {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (γ : ℝ) (hγ : 0 ≤ γ)
    (ν : S → ℝ) (hc : ∀ (x : S × A) (y : S), 0 < ν x.1 →
      0 < γ * (P x).real {y} → 0 < ν y) (x : S × A) :
    γ * (∫ s, missedRow ν s ∂P x) ≤ γ * missedRow ν x.1 := by
  by_cases h : 0 < ν x.1
  · rw [show missedRow ν x.1 = 0 from if_pos h, mul_zero,
      integral_fintype (table_integrable (missedRow ν) (P x)), Finset.mul_sum]
    apply le_of_eq
    apply sum_eq_zero
    intro y _
    rw [smul_eq_mul, ← mul_assoc]
    rcases (mul_nonneg hγ (show 0 ≤ (P x).real {y} from measureReal_nonneg)).eq_or_lt with e | e
    · rw [← e, zero_mul]
    · rw [show missedRow ν y = 0 from if_pos (hc x y h e), mul_zero]
  · rw [show missedRow ν x.1 = 1 from if_neg h]
    apply mul_le_mul_of_nonneg_left _ hγ
    have b := integral_mono (table_integrable (missedRow ν) (P x))
      (integrable_const (μ := P x) (1:ℝ))
      (show missedRow ν ≤ fun _ => (1:ℝ) by
        intro y
        simp only [missedRow]
        split <;> norm_num)
    simpa using b

theorem closed_flow_zero {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (μ : Measure S) (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (d : S × A → ℝ) (hd : inPoly P γ μ d)
    (ν : S → ℝ) (hc : ∀ (x : S × A) (y : S), 0 < ν x.1 →
      0 < γ * (P x).real {y} → 0 < ν y)
    (hi : ∀ s, 0 < μ.real {s} → 0 < ν s) :
    (∑ x, d x * missedRow ν x.1) = 0 := by
  have e := flow_weight P hd (missedRow ν)
  rw [missedRow_initial μ ν hi, mul_zero, zero_add] at e
  let M := ∑ x, d x * missedRow ν x.1
  have hm : 0 ≤ M := by
    refine sum_nonneg fun x _ => mul_nonneg (hd.1 x) ?_
    unfold missedRow
    split <;> norm_num
  have b : M ≤ γ * M := by
    unfold M
    conv_lhs => rw [e]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply sum_le_sum
    intro x _
    rw [mul_left_comm γ (d x), mul_left_comm γ (d x)]
    exact mul_le_mul_of_nonneg_left (missedRow_transition P γ hγ ν hc x) (hd.1 x)
  change M = 0
  by_contra h
  exact (not_lt_of_ge b) (mul_lt_of_lt_one_left (lt_of_le_of_ne hm (Ne.symm h)) hlt)

theorem closed_flow_support {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (μ : Measure S) (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (d : S × A → ℝ) (hd : inPoly P γ μ d)
    (ν : S → ℝ) (hc : ∀ (x : S × A) (y : S), 0 < ν x.1 →
      0 < γ * (P x).real {y} → 0 < ν y)
    (hi : ∀ s, 0 < μ.real {s} → 0 < ν s)
    (s : S) (hs : 0 < visits d s) :
    0 < ν s := by
  by_contra hn
  have e := closed_flow_zero P μ γ hγ hlt d hd ν hc hi
  rw [Fintype.sum_prod_type] at e
  have h (y : S) : 0 ≤ ∑ a, d (y,a) * missedRow ν y := by
    refine sum_nonneg fun a _ => mul_nonneg (hd.1 (y,a)) ?_
    unfold missedRow
    split <;> norm_num
  have b := single_le_sum (f := fun y => ∑ a, d (y,a) * missedRow ν y)
    (fun y _ => h y) (mem_univ s)
  rw [e] at b
  change (∑ a, d (s,a) * missedRow ν s) ≤ 0 at b
  rw [← Finset.sum_mul, show missedRow ν s = 1 from if_neg hn, mul_one] at b
  exact (not_lt_of_ge b) hs

end BanditRLProof.PolicyGradient

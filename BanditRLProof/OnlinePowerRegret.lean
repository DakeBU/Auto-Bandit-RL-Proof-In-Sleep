import BanditRLProof.OnlinePlayModel
/-!
Orabona v10, Algorithm 7.4 and the two regret estimates at the top of printed page 117.
The second estimate allows any nonnegative upper bound on the squared feature sizes.
-/

open Finset
open scoped InnerProductSpace
noncomputable section
namespace BanditRL.OnlineLearning.GroupNorm

/-- Comparator pairing less the scaled squared score. The actual initial score is zero. -/
def blockPotential {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q α : ℝ) (U X : I → E) (k : ℕ) :=
  paired X U - (blockSize q X)^2 / (2 * α * Real.sqrt k)

theorem block_holder {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p q : ℝ} (hpq : Real.HolderConjugate p q) (X U : I → E) :
    paired X U ≤ blockSize q X * blockSize p U := by
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg univ
    (f := fun i => ‖X i‖) (g := fun i => ‖U i‖) hpq.symm
    (fun i _ => norm_nonneg _) (fun i _ => norm_nonneg _)
  simp only [blockSize,grouped,powerSize,abs_norm]
  exact le_trans (sum_le_sum fun i _ => real_inner_le_norm _ _) h

theorem block_end {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p q α : ℝ} (hpq : Real.HolderConjugate p q) (ha : 0 < α)
    (X U : I → E) (T : ℕ) (ht : T ≠ 0) :
    blockPotential q α U X T ≤ α * Real.sqrt T / 2 * (blockSize p U)^2 := by
  have hs : 0 < Real.sqrt (T:ℝ) := by positivity
  unfold blockPotential
  refine le_trans (sub_le_sub (block_holder hpq X U) le_rfl) ?_
  field_simp
  nlinarith [sq_nonneg (blockSize q X - α * Real.sqrt T * blockSize p U)]

theorem block_change {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q : ℝ} (hq : 2 ≤ q) (α : ℝ) (Z : ℕ → I → E) (y : ℕ → ℝ) (k : ℕ) :
    let θ := groupScore q α Z y
    (blockSize q (θ (k+1) - θ k))^2 ≤ (blockSize q (Z k))^2 := by
  intro θ
  let r := paired (Z k) (groupPlay q α k (θ k)) - y k
  have he : θ (k+1) - θ k = (-lossSlope r) • Z k := by
    change θ k - lossSlope r • Z k - θ k = _
    rw [neg_smul]
    abel
  rw [he,(block_norm (by linarith : 1 ≤ q)).2.2.1,mul_pow,sq_abs,neg_sq]
  refine mul_le_of_le_one_left (sq_nonneg _) ?_
  unfold lossSlope
  split
  · norm_num
  · split <;> norm_num

theorem block_step {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q α : ℝ} (hq : 2 ≤ q) (ha : 0 < α) (Z : ℕ → I → E) (y : ℕ → ℝ)
    (U : I → E) (k : ℕ) :
    let θ := groupScore q α Z y
    let D := fun t : ℕ => blockPotential q α U (θ t) t
    paired (θ k - θ (k+1)) (groupPlay q α k (θ k) - U) ≤
      D (k+1) - D k + q/(2*α) * ((blockSize q (Z k))^2 / Real.sqrt ((k:ℝ)+1)) := by
  intro θ D
  let a := α * Real.sqrt ((k:ℝ)+1)
  have hp : 0 < a := by unfold a; positivity
  have hD : (blockSize q (θ k))^2 / (2*a) ≤
      (blockSize q (θ k))^2 / (2*α * Real.sqrt k) := by
    by_cases hk : k = 0
    · subst k
      have hz := ((block_norm (I := I) (E := E) (by linarith : 1 ≤ q)).2.1 0).mpr rfl
      simp [θ,groupScore,hz]
    · apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      unfold a
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by positivity)
  let H := θ (k+1) - θ k
  let W := groupPlay q α k (θ k)
  have hcost : (blockSize q H)^2 ≤ (blockSize q (Z k))^2 := block_change hq α Z y k
  have hm := play_model hq ha k (θ k) H
  dsimp only at hm
  rw [show θ k + H = θ (k+1) from add_sub_cancel _ _] at hm
  have hterm : -paired H W ≤
      (blockSize q (θ k))^2 / (2*a) - (blockSize q (θ (k+1)))^2 / (2*a) +
      q * (blockSize q (Z k))^2 / (2*a) := by
    have hq' : 0 ≤ q := by linarith
    change _ ≤ _ + a * paired H W + _ at hm
    field_simp
    linarith [mul_le_mul_of_nonneg_left hcost hq']
  have he : paired (θ k - θ (k+1)) (W - U) =
      -paired H W + (paired (θ (k+1)) U - paired (θ k) U) := by
    simp only [paired,Pi.sub_apply,inner_sub_right,inner_sub_left,H,sum_sub_distrib]
    ring
  have hc : q/(2*α) * ((blockSize q (Z k))^2 / Real.sqrt ((k:ℝ)+1)) =
      q * (blockSize q (Z k))^2 / (2*a) := by unfold a; ring
  rw [he,hc]
  unfold D blockPotential
  rw [Nat.cast_succ,mul_assoc 2 α]
  unfold a at *
  linarith

theorem power_regret :
  ∀ {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p q α : ℝ}, Real.HolderConjugate p q → 2 ≤ q → 0 < α →
    ∀ (Z : ℕ → I → E) (y : ℕ → ℝ) (U : I → E) (T : ℕ),
      groupGap q α Z y U T ≤ α * Real.sqrt T / 2 * (blockSize p U)^2 +
        q / (2*α) * ∑ k ∈ range T, (blockSize q (Z k))^2 / Real.sqrt ((k:ℝ)+1) := by
  intro I E _ _ _ p q α hpq hq ha Z y U T
  by_cases ht : T = 0
  · subst T
    simp [groupGap]
  let θ := groupScore q α Z y
  let D := fun k : ℕ => blockPotential q α U (θ k) k
  have hz : D 0 = 0 := by simp [D,blockPotential,θ,groupScore,paired]
  have he : D T ≤ α * Real.sqrt T / 2 * (blockSize p U)^2 :=
    block_end hpq ha (θ T) U T ht
  refine (linear_gap q α Z y U T).trans ?_
  calc
    _ ≤ ∑ k ∈ range T, (D (k+1) - D k +
        q/(2*α) * ((blockSize q (Z k))^2 / Real.sqrt ((k:ℝ)+1))) :=
      sum_le_sum fun k _ => block_step hq ha Z y U k
    _ ≤ _ := by
      rw [sum_add_distrib,sum_range_sub D,← mul_sum,hz,sub_zero]
      exact add_le_add he le_rfl

theorem feature_maximum {q α M : ℝ} (hq : 0 ≤ q) (ha : 0 < α) (hm : 0 ≤ M)
    (T : ℕ) (v : ℕ → ℝ) (hv : ∀ k < T, v k ≤ M) :
    q/(2*α) * (∑ k ∈ range T, v k / Real.sqrt ((k:ℝ)+1)) ≤ q * Real.sqrt T / α * M := by
  have hc := BanditRLProof.Tsallis.sum_range_one_div_sqrt_natSucc_le_two_sqrt T
  push_cast at hc
  have hs : (∑ k ∈ range T, v k / Real.sqrt ((k:ℝ)+1)) ≤ M * (2 * Real.sqrt T) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hc hm)
    rw [mul_sum]
    apply sum_le_sum
    intro k hk
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (hv k (mem_range.mp hk)) (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ q/(2*α))) ?_
  exact le_of_eq (by ring)

theorem power_maximum :
  ∀ {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p q α M : ℝ}, Real.HolderConjugate p q → 2 ≤ q → 0 < α → 0 ≤ M →
    ∀ (Z : ℕ → I → E) (y : ℕ → ℝ) (U : I → E) (T : ℕ),
      (∀ k < T, (blockSize q (Z k))^2 ≤ M) →
      groupGap q α Z y U T ≤ α * Real.sqrt T / 2 * (blockSize p U)^2 +
        q * Real.sqrt T / α * M := by
  intro I E _ _ _ p q α M hpq hq ha hm Z y U T hZ
  exact (power_regret hpq hq ha Z y U T).trans (add_le_add le_rfl
    (feature_maximum (by linarith) ha hm T (fun k => (blockSize q (Z k))^2) hZ))

end BanditRL.OnlineLearning.GroupNorm

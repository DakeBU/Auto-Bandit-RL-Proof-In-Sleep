import BanditRLProof.OnlineBalancedScale
import BanditRLProof.TsallisSqrtScheduleSelfBoundingOptimization
/-!
Orabona v10, Section 7.7, printed pp. 116–117. Direct stability argument for the quadratic case.
The last result gives the corrected guarantee for two groups.
-/

open Finset
open scoped InnerProductSpace
noncomputable section
namespace BanditRL.OnlineLearning.GroupNorm

/-- Sum of squared column norms, the squared grouped norm for two quadratic exponents. -/
def columnEnergy {I E : Type*} [Fintype I] [NormedAddCommGroup E] (X : I → E) :=
  ∑ i, ‖X i‖^2

theorem energy_difference {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X Y : I → E) :
    columnEnergy (X-Y) = columnEnergy X - 2 * paired X Y + columnEnergy Y := by
  simp only [columnEnergy,Pi.sub_apply,norm_sub_sq_real,sum_add_distrib,
    sum_sub_distrib,← mul_sum,paired]

theorem scaled_energy {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (U : I → E) : columnEnergy (a • U) = a^2 * columnEnergy U := by
  simp only [columnEnergy,Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← mul_sum]

theorem terminal_energy {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X U : I → E) (a : ℝ) (ha : 0 < a) :
    paired X U - columnEnergy X / (2*a) ≤ a / 2 * columnEnergy U := by
  have he : 0 ≤ columnEnergy (X - a • U) := sum_nonneg fun _ _ => sq_nonneg _
  have hs : paired X (a • U) = a * paired X U := by
    simp only [paired,Pi.smul_apply,real_inner_smul_right,← mul_sum]
  rw [energy_difference,hs,scaled_energy] at he
  field_simp
  linarith

theorem increment_cost {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α : ℝ) (Z : ℕ → I → E) (y : ℕ → ℝ) (k : ℕ) :
    let θ := groupScore 2 α Z y
    columnEnergy (θ k - θ (k+1)) ≤ columnEnergy (Z k) := by
  intro θ
  let r := paired (Z k) (groupPlay 2 α k (θ k)) - y k
  have ht : θ k - θ (k+1) = lossSlope r • Z k := sub_sub_cancel _ _
  rw [ht,scaled_energy]
  refine mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) ?_
  unfold lossSlope
  split
  · norm_num
  · split <;> norm_num

theorem energy_step {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α : ℝ) (ha : 0 < α) (Z : ℕ → I → E) (y : ℕ → ℝ) (U : I → E) (k : ℕ) :
    let θ := groupScore 2 α Z y
    let D := fun t : ℕ => paired (θ t) U - columnEnergy (θ t) / (2*(α*Real.sqrt t))
    paired (θ k - θ (k+1)) (groupPlay 2 α k (θ k) - U) ≤
      D (k+1) - D k + 1/(2*α) * (columnEnergy (Z k) / Real.sqrt ((k:ℝ)+1)) := by
  intro θ D
  let a := α * Real.sqrt ((k:ℝ)+1)
  have hp : 0 < a := by unfold a; positivity
  have hD : columnEnergy (θ k) / (2*a) ≤
      columnEnergy (θ k) / (2*(α * Real.sqrt k)) := by
    by_cases hk : k = 0
    · subst k
      simp [θ,groupScore,columnEnergy]
    · apply div_le_div_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by linarith)) ha.le) (by norm_num)
  let G := θ k - θ (k+1)
  have hi : columnEnergy G ≤ columnEnergy (Z k) := increment_cost α Z y k
  have hv : columnEnergy (θ (k+1)) =
      columnEnergy (θ k) - 2 * paired G (θ k) + columnEnergy G := by
    have e := energy_difference (θ k) G
    have hs : paired (θ k) G = paired G (θ k) :=
      sum_congr rfl fun _ _ => real_inner_comm _ _
    rwa [hs,show θ k - G = θ (k+1) from sub_sub_cancel _ _] at e
  have he : paired G (groupPlay 2 α k (θ k) - U) =
      1/a * paired G (θ k) - (paired (θ k) U - paired (θ (k+1)) U) := by
    rw [quadratic_play]
    simp only [paired,Pi.sub_apply,inner_sub_right,Pi.smul_apply,real_inner_smul_right,
      sum_sub_distrib,← mul_sum,a,G,inner_sub_left]
    ring
  rw [he]
  have hm : 1/(2*α) * (columnEnergy (Z k) / Real.sqrt ((k:ℝ)+1)) =
      columnEnergy (Z k) / (2*a) := by unfold a; ring
  have hq : 1/a * paired G (θ k) ≤ columnEnergy (θ k) / (2*a) -
      columnEnergy (θ (k+1)) / (2*a) + columnEnergy (Z k) / (2*a) := by
    field_simp
    linarith
  rw [hm]
  unfold D
  rw [Nat.cast_succ]
  unfold a at *
  linarith

theorem quadratic_regret :
  ∀ {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α : ℝ), 0 < α → ∀ (Z : ℕ → I → E) (y : ℕ → ℝ) (U : I → E) (T : ℕ),
    groupGap 2 α Z y U T ≤ α * Real.sqrt T / 2 * columnEnergy U +
      1 / (2*α) * ∑ k ∈ range T, columnEnergy (Z k) / Real.sqrt ((k:ℝ)+1) := by
  intro I E _ _ _ α ha Z y U T
  by_cases ht : T = 0
  · subst T
    simp [groupGap]
  let θ := groupScore 2 α Z y
  let D := fun t : ℕ => paired (θ t) U - columnEnergy (θ t) / (2*(α*Real.sqrt t))
  have hz : D 0 = 0 := by simp [D,θ,groupScore,paired,columnEnergy]
  have he : D T ≤ α * Real.sqrt T / 2 * columnEnergy U :=
    terminal_energy (θ T) U (α * Real.sqrt T) (by positivity)
  refine (linear_gap 2 α Z y U T).trans ?_
  calc
    _ ≤ ∑ k ∈ range T, (D (k+1) - D k +
        1/(2*α) * (columnEnergy (Z k) / Real.sqrt ((k:ℝ)+1))) :=
      sum_le_sum fun k _ => energy_step α ha Z y U k
    _ ≤ _ := by
      rw [sum_add_distrib,sum_range_sub D,← mul_sum,hz,sub_zero]
      exact add_le_add he le_rfl

theorem maximum_regret :
  ∀ {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (α M : ℝ), 0 < α → 0 ≤ M →
    ∀ (Z : ℕ → I → E) (y : ℕ → ℝ) (U : I → E) (T : ℕ),
    (∀ k < T, columnEnergy (Z k) ≤ M) →
    groupGap 2 α Z y U T ≤ α * Real.sqrt T / 2 * columnEnergy U + Real.sqrt T / α * M := by
  intro I E _ _ _ α M ha hm Z y U T hZ
  refine (quadratic_regret α ha Z y U T).trans (add_le_add le_rfl ?_)
  have hc := BanditRLProof.Tsallis.sum_range_one_div_sqrt_natSucc_le_two_sqrt T
  push_cast at hc
  have hs : (∑ k ∈ range T, columnEnergy (Z k) / Real.sqrt ((k:ℝ)+1)) ≤
      M * (2 * Real.sqrt T) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hc hm)
    rw [mul_sum]
    apply sum_le_sum
    intro k hk
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (hZ k (mem_range.mp hk)) (by positivity)
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1/(2*α))).trans ?_
  exact le_of_eq (by ring)

theorem two_group_regret :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ), 0 < L → ∀ (Z : ℕ → Fin 2 → E) (y : ℕ → ℝ) (U : Fin 2 → E) (T : ℕ),
    (∀ k < T, ∀ i, ‖Z k i‖ ≤ L) →
    groupGap (groupExponent 2) (balancedScale 2 L) Z y U T ≤
      L * groupCoefficient 2 * ((∑ i, ‖U i‖)^2 / 2 + 1) * Real.sqrt T := by
  intro E _ _ L hL Z y U T hZ
  have hq : groupExponent 2 = 2 := by
    unfold groupExponent
    push_cast
    exact max_eq_right (by linarith [Real.log_two_lt_d9])
  have hc : groupCoefficient 2 = 2 := by
    unfold groupCoefficient
    push_cast
    exact log_factor
  have ha := (balanced_identity 2 L (by decide) hL).2.1
  rw [hc] at ha
  have hU : columnEnergy U ≤ (∑ i, ‖U i‖)^2 := by
    rw [columnEnergy,Fin.sum_univ_two,Fin.sum_univ_two]
    nlinarith [mul_nonneg (norm_nonneg (U 0)) (norm_nonneg (U 1))]
  have hm : ∀ k < T, columnEnergy (Z k) ≤ 2 * L^2 := by
    intro k hk
    rw [columnEnergy,Fin.sum_univ_two,two_mul]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hZ k hk 0) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hZ k hk 1) 2)
  rw [hq,ha,hc]
  refine (maximum_regret (L*2) (2*L^2) (by positivity) (by positivity) Z y U T hm).trans ?_
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hU
    (by positivity : 0 ≤ L * 2 * Real.sqrt T / 2)) le_rfl) ?_
  field_simp
  nlinarith [mul_nonneg hL.le (Real.sqrt_nonneg (T:ℝ))]

end BanditRL.OnlineLearning.GroupNorm

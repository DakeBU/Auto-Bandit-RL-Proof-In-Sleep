import BanditRLProof.OnlineGroupPower
import BanditRLProof.OnlineQuadraticGroups
/-!
Orabona v10, Algorithm 7.4 on printed page 116.
A one-step upper estimate with exactly the play used in the update. Any real inner product space is allowed.
-/

open Finset
open scoped InnerProductSpace
noncomputable section
namespace BanditRL.OnlineLearning.GroupNorm

/-- Outer finite power norm of the tuple of column norms. -/
def blockSize {I E : Type*} [Fintype I] [NormedAddCommGroup E] (q : ℝ) (X : I → E) :=
  grouped (fun z : E => ‖z‖) (powerSize q) X

theorem block_norm {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ} (hq : 1 ≤ q) : normLaw (blockSize (I := I) (E := E) q) := by
  obtain ⟨hn,hs⟩ := power_norm (I := I) hq
  exact grouped_norm (p := fun z : E => ‖z‖)
    ⟨norm_nonneg,fun _ => norm_eq_zero,fun a x => norm_smul a x,norm_add_le⟩ hn hs

theorem column_linear {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q : ℝ) (X H : I → E) :
    let r := fun i => ‖X i‖
    let z := fun i => ‖X i + H i‖
    powerSlope q r (z-r) ≤
      (∑ i, ‖X i‖ ^ (q-2) * ⟪H i, X i⟫_ℝ) +
      powerCharge q r (fun i => ‖H i‖) / 2 := by
  intro r z
  unfold powerSlope powerCharge
  rw [sum_div,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [r,z,Pi.sub_apply,abs_norm]
  have h : ‖X i‖ * (‖X i + H i‖ - ‖X i‖) ≤ ⟪H i, X i⟫_ℝ + ‖H i‖^2/2 := by
    have he := norm_add_sq_real (X i) (H i)
    rw [real_inner_comm] at he
    nlinarith [sq_nonneg (‖X i + H i‖ - ‖X i‖)]
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ ‖X i‖ ^ (q-2) by positivity)]

theorem play_pair {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q α : ℝ} (hq : 2 ≤ q) (ha : 0 < α) (k : ℕ) (X H : I → E) (hx : X ≠ 0) :
    let r := fun i => ‖X i‖
    α * Real.sqrt ((k:ℝ)+1) * paired H (groupPlay q α k X) =
      (powerEnergy q r) ^ (2/q-1) * ∑ i, ‖X i‖ ^ (q-2) * ⟪H i, X i⟫_ℝ := by
  classical
  intro r
  have hr : r ≠ 0 := by
    intro he
    exact hx (funext fun i => norm_eq_zero.mp (congrFun he i))
  have he := energy_positive hq hr
  have heq : (∑ j, ‖X j‖ ^ q) = powerEnergy q r := by simp [powerEnergy,r]
  rw [groupPlay,if_neg hx,paired,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [real_inner_smul_right,heq,show 2/q-1 = -(1-2/q) by ring,
    Real.rpow_neg he.le]
  have hd : 0 < (powerEnergy q r) ^ (1-2/q) := by positivity
  field_simp

theorem play_linear {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q α : ℝ} (hq : 2 ≤ q) (ha : 0 < α) (k : ℕ) (X H : I → E) (hx : X ≠ 0) :
    let r := fun i => ‖X i‖
    let z := fun i => ‖X i + H i‖
    squareSlope q r (z-r) ≤
      2 * (α * Real.sqrt ((k:ℝ)+1) * paired H (groupPlay q α k X)) + (blockSize q H)^2 := by
  intro r z
  have hr : r ≠ 0 := by
    intro he
    exact hx (funext fun i => norm_eq_zero.mp (congrFun he i))
  have hc := powered_charge hq hr (fun i => ‖H i‖)
  have he := energy_positive hq hr
  have hl := mul_le_mul_of_nonneg_left (column_linear q X H)
    (show 0 ≤ (powerEnergy q r) ^ (2/q-1) by positivity)
  rw [play_pair hq ha k X H hx]
  unfold squareSlope blockSize grouped
  dsimp [z,r] at *
  linarith

theorem play_model :
  ∀ {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {q α : ℝ}, 2 ≤ q → 0 < α → ∀ (k : ℕ) (X H : I → E),
    let c := α * Real.sqrt ((k:ℝ)+1)
    (blockSize q (X+H))^2 / 2 ≤ (blockSize q X)^2 / 2 +
      c * paired H (groupPlay q α k X) + q/2 * (blockSize q H)^2 := by
  intro I E _ _ _ q α hq ha k X H c
  by_cases hx : X = 0
  · subst X
    have hz : groupPlay q α k (0 : I → E) = 0 := by simp [groupPlay]
    rw [hz,zero_add]
    have h0 : paired H 0 = 0 := by simp [paired]
    rw [h0,mul_zero,add_zero]
    nlinarith [sq_nonneg (blockSize q (0 : I → E)),sq_nonneg (blockSize q H)]
  let r := fun i => ‖X i‖
  let z := fun i => ‖X i + H i‖
  have hu := power_upper hq r (z-r)
  rw [add_sub_cancel] at hu
  have hn : normLaw (fun x : E => ‖x‖) :=
    ⟨norm_nonneg,fun _ => norm_eq_zero,fun a x => norm_smul a x,norm_add_le⟩
  obtain ⟨ho,hs⟩ := power_norm (I := I) (show 1 ≤ q by linarith)
  have hc : powerSize q (z-r) ≤ blockSize q H := size_change hn ho hs X H
  have hs' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ho.1 _) hc 2)
    (show 0 ≤ 2*(q-1)/2 by linarith)
  have hl := play_linear hq ha k X H hx
  change squareSlope q r (z-r) ≤ 2 * (c * paired H (groupPlay q α k X)) + (blockSize q H)^2 at hl
  change (powerSize q z)^2 / 2 ≤ (powerSize q r)^2 / 2 + _ + _
  linarith

end BanditRL.OnlineLearning.GroupNorm

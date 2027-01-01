import BanditRLProof.OnlineLearningRegret
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Orabona, Algorithm 12.3 and Theorem 12.16. The scale is signed. Only the linearized regret splits exactly. -/

open BanditRL.OnlineLearning Finset
noncomputable section
namespace BanditRL.OnlineMagnitudeDirection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Direction (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (t : ℕ) → (Fin t → (E →L[ℝ] ℝ)) → {v : E // ‖v‖ ≤ 1}

abbrev Magnitude := (t : ℕ) → (Fin t → ℝ) → ℝ

variable (D : Direction E) (Z : Magnitude) (g : ℕ → E →L[ℝ] ℝ)

def direction (t : ℕ) : E := (D t (fun i => g i.val)).val

def slope (t : ℕ) : ℝ := g t (direction D g t)

def scale (t : ℕ) : ℝ := Z t (fun i => slope D g i.val)

def play (t : ℕ) : E := scale D Z g t • direction D g t

def scalarLoss (t : ℕ) (z : ℝ) := slope D g t * z

def directionLoss (t : ℕ) (v : E) := g t v

theorem play_prefix (g' : ℕ → E →L[ℝ] ℝ) (t : ℕ) (h : ∀ i < t, g i = g' i) :
    play D Z g t = play D Z g' t := by
  have hd (k : ℕ) (hk : k ≤ t) : direction D g k = direction D g' k := by
    unfold direction
    have he : (fun i : Fin k => g i.val) = (fun i : Fin k => g' i.val) :=
      funext fun i => h _ (lt_of_lt_of_le i.isLt hk)
    rw [he]
  have hs : (fun i : Fin t => slope D g i.val) = (fun i : Fin t => slope D g' i.val) := by
    funext i
    rw [slope, slope, h _ i.isLt, hd _ i.isLt.le]
  rw [play, play, scale, scale, hs, hd _ le_rfl]

theorem slope_bound (t : ℕ) : |slope D g t| ≤ ‖g t‖ := by
  exact ((g t).le_opNorm (direction D g t)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (D t (fun i => g i.val)).property)

theorem split_regret (loss : ℕ → E → ℝ) (T : ℕ)
    (h : ∀ t < T, ∀ v, loss t (play D Z g t) + g t (v - play D Z g t) ≤ loss t v) :
    (∀ u, comparatorRegret loss (play D Z g) u T ≤
        ∑ t ∈ range T, g t (play D Z g t - u)) ∧
    (∀ u : E, u ≠ 0 → ‖‖u‖⁻¹ • u‖ = 1 ∧
        (∑ t ∈ range T, g t (play D Z g t - u)) =
          comparatorRegret (scalarLoss D g) (scale D Z g) ‖u‖ T +
          ‖u‖ * comparatorRegret (directionLoss g) (direction D g) (‖u‖⁻¹ • u) T) ∧
    comparatorRegret loss (play D Z g) 0 T ≤
      comparatorRegret (scalarLoss D g) (scale D Z g) 0 T := by
  have support (u : E) : comparatorRegret loss (play D Z g) u T ≤
      ∑ t ∈ range T, g t (play D Z g t - u) := by
    rw [comparatorRegret_eq_sum]
    apply sum_le_sum
    intro t ht
    have hv := h t (mem_range.mp ht) u
    rw [map_sub] at hv ⊢
    linarith
  refine ⟨support, ?_, (support 0).trans ?_⟩
  · intro u hu
    refine ⟨norm_smul_inv_norm (𝕜 := ℝ) hu, ?_⟩
    rw [comparatorRegret_eq_sum, comparatorRegret_eq_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    have hn : ‖u‖ * (g t) (‖u‖⁻¹ • u) = g t u := by
      rw [map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_mul]
    rw [map_sub, play, map_smul, smul_eq_mul]
    unfold scalarLoss slope directionLoss
    rw [mul_sub, hn]
    ring
  · rw [comparatorRegret_eq_sum]
    apply le_of_eq
    apply sum_congr rfl
    intro t _
    rw [sub_zero, play, map_smul, smul_eq_mul]
    unfold scalarLoss slope
    ring

end BanditRL.OnlineMagnitudeDirection

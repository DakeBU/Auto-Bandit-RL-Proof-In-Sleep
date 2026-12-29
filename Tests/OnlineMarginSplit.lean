import BanditRLProof.OnlineMarginSplit
import Mathlib.Tactic

open Finset
open scoped Classical

noncomputable section
namespace Tests.OnlineMarginSplitCanary

open BanditRL.OnlineTraining

def mixedRows : (ℝ × ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![p.1,-p.1,p.2]
  map_add' a b := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' a b := by ext i; fin_cases i <;> simp

theorem escape_third : movable mixedRows 2 := by
  refine ⟨(0,1),?_,?_⟩
  · intro i
    fin_cases i <;> simp [mixedRows]
  · simp [mixedRows]

theorem fixed_first : ¬ movable mixedRows 0 := by
  rintro ⟨v,hv,h⟩
  exact (not_le.mpr (show 0 < v.1 from h)) (neg_nonneg.mp (show 0 ≤ -v.1 from hv 1))

theorem fixed_second : ¬ movable mixedRows 1 := by
  rintro ⟨v,hv,h⟩
  exact (not_lt.mpr (show 0 ≤ v.1 from hv 0)) (neg_pos.mp (show 0 < -v.1 from h))

theorem split_coordinates (a b : ℝ) :
    fixedMargins mixedRows (a,b) = ![a,-a,0] := by
  funext i
  fin_cases i <;> simp [fixedMargins, fixed_first, fixed_second, escape_third] <;> rfl

theorem all_rows (i : Fin 3) : movable (LinearMap.id (R := ℝ) (M := Fin 3 → ℝ)) i :=
  ⟨fun _ => 1, fun _ => zero_le_one, zero_lt_one⟩

theorem no_rows : ∃ v, ∀ i,
    0 ≤ (0 : ℝ →ₗ[ℝ] (Fin 0 → ℝ)) v i ∧
    (movable (0 : ℝ →ₗ[ℝ] (Fin 0 → ℝ)) i → 1 ≤ (0 : ℝ →ₗ[ℝ] (Fin 0 → ℝ)) v i) :=
  common_escape _

end Tests.OnlineMarginSplitCanary

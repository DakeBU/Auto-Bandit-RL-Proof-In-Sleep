import BanditRLProof.OnlineLogisticTraining
import BanditRLProof.OnlineLogisticSeparation
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Example 3.5 and Problem 3.1, pp. 26 and 33.
Separate coordinates of a finite linear score map by whether a nonnegative score vector can strictly increase them. The masked image has no nonzero nonnegative vector.
-/

open Finset
open scoped Classical

noncomputable section
namespace BanditRL.OnlineTraining

def movable {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    (A : E →ₗ[ℝ] (Fin N → ℝ)) (i : Fin N) : Prop :=
  ∃ v, (∀ j, 0 ≤ A v j) ∧ 0 < A v i

def fixedMargins {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    (A : E →ₗ[ℝ] (Fin N → ℝ)) : E →ₗ[ℝ] (Fin N → ℝ) :=
  LinearMap.pi fun i => if movable A i then 0 else (LinearMap.proj i).comp A

theorem common_escape {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    (A : E →ₗ[ℝ] (Fin N → ℝ)) :
    ∃ v, ∀ i, 0 ≤ A v i ∧ (movable A i → 1 ≤ A v i) := by
  have step (i : Fin N) :
      ∃ v, (∀ j, 0 ≤ A v j) ∧ (movable A i → 1 ≤ A v i) := by
    by_cases h : movable A i
    · obtain ⟨v,hv,hi⟩ := h
      refine ⟨(A v i)⁻¹ • v, ?_, fun _ => ?_⟩
      · intro j
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr hi.le) (hv j)
      · rw [map_smul, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hi.ne']
    · exact ⟨0, fun _ => by simp, fun e => (h e).elim⟩
  choose d hn hd using step
  refine ⟨∑ j, d j, fun i => ?_⟩
  rw [map_sum, Finset.sum_apply]
  exact ⟨sum_nonneg (fun j _ => hn j i), fun h =>
    (hd i h).trans (single_le_sum (f := fun j => A (d j) i) (fun j _ => hn j i) (mem_univ i))⟩

theorem lift_fixed {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    (A : E →ₗ[ℝ] (Fin N → ℝ)) (x : E)
    (hx : ∀ i, 0 ≤ fixedMargins A x i) :
    ∃ u, (∀ i, 0 ≤ A u i) ∧ ∀ i, ¬ movable A i → A u i = A x i := by
  obtain ⟨v, hv⟩ := common_escape A
  let c := ∑ j, |A x j|
  have hc : 0 ≤ c := sum_nonneg (fun _ _ => abs_nonneg _)
  have hz (i : Fin N) (h : ¬ movable A i) : A v i = 0 :=
    le_antisymm (le_of_not_gt (fun hp => h ⟨v, fun j => (hv j).1, hp⟩)) (hv i).1
  refine ⟨x + c • v, ?_, ?_⟩
  · intro i
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h : movable A i
    · have b : |A x i| ≤ c := single_le_sum (f := fun j => |A x j|)
        (fun _ _ => abs_nonneg _) (mem_univ _)
      linarith only [neg_le_abs (A x i), b, le_mul_of_one_le_right hc ((hv i).2 h)]
    · rw [hz i h, mul_zero, add_zero]
      simpa [fixedMargins, h] using hx i
  · intro i h
    simp [hz i h]

theorem fixed_nonnegative {E : Type*} [AddCommGroup E] [Module ℝ E] {N : ℕ}
    (A : E →ₗ[ℝ] (Fin N → ℝ)) :
    ∀ q ∈ LinearMap.range (fixedMargins A), (∀ i, 0 ≤ q i) → q = 0 := by
  rintro _ ⟨x, rfl⟩ hx
  obtain ⟨u, hu, he⟩ := lift_fixed A x hx
  funext i
  by_cases h : movable A i
  · simp [fixedMargins, h]
  · have e : A u i = 0 :=
      le_antisymm (le_of_not_gt (fun hp => h ⟨u, hu, hp⟩)) (hu i)
    rw [he i h] at e
    simp [fixedMargins, h, e]

end BanditRL.OnlineTraining

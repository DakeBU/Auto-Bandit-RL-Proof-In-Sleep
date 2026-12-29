import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
/-!
Orabona v10, Definitions 7.18 and 7.19, printed p. 115.
The intervening claim fails for a general outer norm. Absolute symmetry suffices.
-/

open Finset
noncomputable section
namespace BanditRL.OnlineLearning.GroupNorm

/-- Real norm axioms without fixing an ambient topology. -/
def normLaw {E : Type*} [AddCommGroup E] [Module ℝ E] (p : E → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ (∀ x, p x = 0 ↔ x = 0) ∧
  (∀ r : ℝ, ∀ x, p (r • x) = |r| * p x) ∧
  ∀ x y, p (x+y) ≤ p x + p y

/-- Apply the column norm first and the outer function to the resulting vector. -/
def grouped {I E : Type*} (p : E → ℝ) (q : (I → ℝ) → ℝ) (X : I → E) :=
  q (fun i => p (X i))

/-- Invariance under every permutation and independent sign choice. -/
def absoluteSymmetry {I : Type*} (q : (I → ℝ) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm I) (s : I → ℝ), (∀ i, |s i| = 1) →
    ∀ x : I → ℝ, q (fun i => s i * x (σ i)) = q x

/-- A two-coordinate norm with a large difference penalty. -/
def skewSize (x : Bool → ℝ) := 2 * |x false - x true| + |x false| + |x true|

theorem skew_norm : normLaw skewSize := by
  refine ⟨fun x => by unfold skewSize; positivity,?_,?_,?_⟩
  · intro x
    constructor
    · intro h
      unfold skewSize at h
      have h₁ : |x false| = 0 := by
        linarith [abs_nonneg (x false),abs_nonneg (x true),abs_nonneg (x false - x true)]
      have h₂ : |x true| = 0 := by
        linarith [abs_nonneg (x false),abs_nonneg (x true),abs_nonneg (x false - x true)]
      funext i
      cases i
      · exact abs_eq_zero.mp h₁
      · exact abs_eq_zero.mp h₂
    · rintro rfl
      simp [skewSize]
  · intro r x
    simp only [skewSize,Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
    ring
  · intro x y
    simp only [skewSize,Pi.add_apply]
    rw [show x false + y false - (x true + y true) =
      x false - x true + (y false - y true) by ring]
    linarith [abs_add_le (x false - x true) (y false - y true),
      abs_add_le (x false) (y false),abs_add_le (x true) (y true)]

theorem skew_failure :
  normLaw (fun x : ℝ => |x|) ∧ normLaw skewSize ∧ ¬ absoluteSymmetry skewSize ∧
    ∃ X Y : Bool → ℝ, grouped (fun x : ℝ => |x|) skewSize X = 2 ∧
      grouped (fun x : ℝ => |x|) skewSize Y = 2 ∧
      grouped (fun x : ℝ => |x|) skewSize (X+Y) = 6 ∧
      ¬ normLaw (grouped (fun x : ℝ => |x|) skewSize) := by
  let X : Bool → ℝ := fun _ => 1
  let Y : Bool → ℝ := fun i => if i then -1 else 1
  let G := grouped (fun x : ℝ => |x|) skewSize
  have hx : G X = 2 := by norm_num [G,grouped,X,skewSize]
  have hy : G Y = 2 := by norm_num [G,grouped,Y,skewSize]
  have hs : G (X+Y) = 6 := by norm_num [G,grouped,X,Y,skewSize]
  refine ⟨⟨abs_nonneg, fun x => abs_eq_zero, fun r x => abs_mul r x,
    abs_add_le⟩,skew_norm,?_,X,Y,hx,hy,hs,?_⟩
  · intro h
    have he := h (Equiv.refl Bool) Y (by intro i; cases i <;> norm_num [Y]) X
    norm_num [X,Y,skewSize] at he
  · intro h
    have hh : G (X+Y) ≤ G X + G Y := h.2.2.2 X Y
    linarith

theorem shrink_one {I : Type*} {q : (I → ℝ) → ℝ} (hq : normLaw q)
    (hs : absoluteSymmetry q) (x y : I → ℝ) (i : I) (h : |x i| ≤ |y i|)
    (he : ∀ j, j ≠ i → x j = y j) : q x ≤ q y := by
  classical
  by_cases hz : y i = 0
  · rw [hz, abs_zero] at h
    have eq : x = y := by
      funext j
      by_cases hj : j = i
      · subst j
        exact (abs_eq_zero.mp (le_antisymm h (abs_nonneg _))).trans hz.symm
      · exact he j hj
    exact le_of_eq (congrArg q eq)
  let s : I → ℝ := fun j => if j = i then -1 else 1
  let z := fun j => s j * y j
  have hzq : q z = q y := hs (Equiv.refl I) s
    (fun j => by unfold s; split <;> norm_num) y
  let t := x i / y i
  have ht : |t| ≤ 1 := by
    unfold t
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hz), one_mul]
    exact h
  have hp := abs_le.mp ht
  have heq : (2:ℝ) • x = (1+t) • y + (1-t) • z := by
    funext j
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,z,s]
    by_cases hj : j = i
    · subst j
      rw [if_pos rfl]
      have hty : t * y i = x i := div_mul_cancel₀ _ hz
      linarith
    · rw [if_neg hj,he j hj]
      ring
  have hh := hq.2.2.2 ((1+t) • y) ((1-t) • z)
  rw [← heq, hq.2.2.1, hq.2.2.1, hq.2.2.1, hzq,
    abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),
    abs_of_nonneg (show 0 ≤ 1+t by linarith),
    abs_of_nonneg (show 0 ≤ 1-t by linarith)] at hh
  linarith

theorem coordinate_mono :
  ∀ {I : Type*} [Fintype I] {q : (I → ℝ) → ℝ}, normLaw q → absoluteSymmetry q →
    ∀ x y : I → ℝ, (∀ i, |x i| ≤ |y i|) → q x ≤ q y := by
  intro I _ q hq hs x y h
  classical
  let z := fun (s : Finset I) i => if i ∈ s then x i else y i
  have haux (s : Finset I) : q (z s) ≤ q y := by
    induction s using Finset.induction_on with
    | empty => simp [z]
    | @insert i s hi ih =>
      refine (shrink_one hq hs (z (insert i s)) (z s) i ?_ ?_).trans ih
      · simpa [z,hi] using h i
      · intro j hj
        simp [z,hj]
  simpa [z] using haux univ

theorem grouped_norm :
  ∀ {I E : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E]
    {p : E → ℝ} {q : (I → ℝ) → ℝ}, normLaw p → normLaw q →
    absoluteSymmetry q → normLaw (grouped p q) := by
  intro I E _ _ _ p q hp hq hs
  refine ⟨fun _ => hq.1 _,?_,?_,?_⟩
  · intro X
    rw [grouped,hq.2.1]
    constructor
    · intro hx
      exact funext fun i => (hp.2.1 _).mp (congrFun hx i)
    · rintro rfl
      exact funext fun i => (hp.2.1 _).mpr rfl
  · intro r X
    have he : (fun i => p ((r • X) i)) = |r| • (fun i => p (X i)) :=
      funext fun i => hp.2.2.1 r (X i)
    rw [grouped, he, hq.2.2.1, abs_abs]
    rfl
  · intro X Y
    refine le_trans (coordinate_mono hq hs _ _ ?_)
      (hq.2.2.2 (fun i => p (X i)) (fun i => p (Y i)))
    intro i
    simp only [Pi.add_apply]
    rw [abs_of_nonneg (hp.1 _),abs_of_nonneg (add_nonneg (hp.1 _) (hp.1 _))]
    exact hp.2.2.2 _ _

end BanditRL.OnlineLearning.GroupNorm

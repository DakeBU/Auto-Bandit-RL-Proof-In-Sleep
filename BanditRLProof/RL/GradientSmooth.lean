import BanditRLProof.OnlineDualSize
import BanditRLProof.OnlineSmoothRelative
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, p. 116.
Equation (9.3). The signed support of the difference of derivatives is exactly the distance between the gradients. For a nonnegative modulus this identifies the whole-space relative smoothness predicate.
-/

open Finset
open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineConvex

noncomputable section
namespace BanditRLProof.PolicyGradient

def gradientSmooth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (J : E → ℝ) (β : ℝ) : Prop :=
  Differentiable ℝ J ∧ ∀ x y, ‖gradient J x - gradient J y‖ ≤ β * ‖x-y‖

theorem gradient_dual_distance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] (J : E → ℝ) (x y : E) :
    supportValue (fun z => ‖z‖) (fun u => fderiv ℝ J x u - fderiv ℝ J y u) =
      ‖gradient J x - gradient J y‖ := by
  have e (a u : E) : inner ℝ (gradient J a) u = fderiv ℝ J a u := by
    rw [gradient, ← InnerProductSpace.toDual_apply_apply,
      (InnerProductSpace.toDual ℝ E).apply_symm_apply]
  rw [← euclidean_dual (gradient J x - gradient J y)]
  unfold dualSize
  simp only [inner_sub_left, e]

theorem smooth_equiv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {J : E → ℝ} {β : ℝ}
    (hb : 0 ≤ β) :
    gradientSmooth J β ↔ smoothRelative (fun z => ‖z‖) J Set.univ β := by
  constructor
  · rintro ⟨hd,hl⟩
    refine ⟨hb, ⟨Set.univ, isOpen_univ, Set.Subset.rfl, hd.differentiableOn⟩, ?_⟩
    intro x _ y _
    rw [gradient_dual_distance]
    exact hl x y
  · rintro ⟨_,⟨W, hw, hi, hd⟩, hl⟩
    refine ⟨fun x => hd.differentiableAt (hw.mem_nhds (hi (Set.mem_univ x))), ?_⟩
    intro x y
    rw [← gradient_dual_distance]
    exact hl x (Set.mem_univ _) y (Set.mem_univ _)

end BanditRLProof.PolicyGradient

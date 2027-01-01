import BanditRLProof.OnlineSmoothRelative
open Finset
open Set
noncomputable section
open BanditRL.OnlineLearning.GroupNorm
namespace Tests.OnlineSmoothRelativeCanary

theorem zero_modulus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {p f : E → ℝ}
    (hp : normLaw p) (hf : smoothRelative p f univ 0) (hl : BddBelow (range f)) (x : E) :
    supportValue p (fderiv ℝ f x) = 0 := by
  have h := smooth_gradient hp hf hl x
  nlinarith [sq_nonneg (supportValue p (fderiv ℝ f x))]

theorem same_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {p f : E → ℝ} {V : Set E} {s : ℝ}
    (hp : normLaw p) (hf : smoothRelative p f V s) {x : E} (hx : x ∈ V) :
    |f x - f x - fderiv ℝ f x (x-x)| ≤ s / 2 * (p (x-x))^2 :=
  smooth_remainder hp hf x x (fun _ _ => by simpa using hx)

theorem midpoint_gap : ¬ ConvexOn ℝ univ (fun x : ℝ => -(x^2)) :=
  negative_square.2

end Tests.OnlineSmoothRelativeCanary

import BanditRLProof.OnlineGroupedSmooth
open Finset
open Set
noncomputable section
open BanditRL.OnlineLearning.GroupNorm
namespace Tests.OnlineGroupedSmoothCanary

theorem zero_column {I E : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E]
    {p : E → ℝ} {q : (I → ℝ) → ℝ} (hp : normLaw p) (hq : normLaw q)
    (hs : absoluteSymmetry q) (H : I → E) :
    q ((fun i => p (0 + H i)) - (fun _ : I => p 0)) ≤ grouped p q H :=
  size_change hp hq hs 0 H

theorem derivative_exists {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p : E → ℝ} {q : (I → ℝ) → ℝ} {a b : ℝ}
    (hp : normLaw p) (hq : normLaw q) (hs : absoluteSymmetry q) (ht : orthantTriangle q)
    (ha : squareSmooth p a) (hb : squareSmooth q b) (X : I → E) :
    DifferentiableAt ℝ (fun Y => (grouped p q Y)^2) X := by
  obtain ⟨W,hw,hsub,hd⟩ := (grouped_smooth hp hq hs ht ha hb).2.1
  exact hd.differentiableAt (hw.mem_nhds (hsub (mem_univ _)))

theorem original_columns {d n : ℕ} {p : (Fin d → ℝ) → ℝ} {q : (Fin n → ℝ) → ℝ}
    {a b : ℝ} (hp : normLaw p) (_hp' : absoluteSymmetry p)
    (hq : normLaw q) (hs : absoluteSymmetry q) (ht : orthantTriangle q)
    (ha : squareSmooth p a) (hb : squareSmooth q b) :
    squareSmooth (grouped p q) (a+b) :=
  grouped_smooth hp hq hs ht ha hb

end Tests.OnlineGroupedSmoothCanary

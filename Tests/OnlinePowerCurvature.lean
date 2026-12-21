import BanditRLProof.OnlinePowerCurvature
open Finset
open Set
noncomputable section
open BanditRL.OnlineLearning.GroupNorm
namespace Tests.OnlinePowerCurvatureCanary

theorem through_zero {I : Type*} [Fintype I] {p : ℝ} (hp : 2 ≤ p) (h : I → ℝ) :
    HasDerivAt (fun s : ℝ => squareSlope p (s • h) h) (2 * (powerSize p h)^2) 0 := by
  simpa using zero_line_curvature hp 0 h (t := 0) (by simp)

theorem along_constant {I : Type*} [Fintype I] {p : ℝ} (hp : 2 ≤ p) (x : I → ℝ) :
    HasDerivAt (fun s : ℝ => (powerSize p (x + s • (0:I → ℝ)))^2) 0 1 := by
  simpa [squareSlope,powerSlope] using square_line_derivative hp x 0 1

theorem empty_derivative (p : ℝ) (hp : 2 ≤ p) (x h : Fin 0 → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (powerSize p (x + s • h))^2) 0 t := by
  simpa [squareSlope,powerSlope] using (line_curvature hp x h t).1

end Tests.OnlinePowerCurvatureCanary

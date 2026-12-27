import BanditRLProof.OnlineBoxLinear
import Tests.OnlineBoxPath
import Tests.OnlineBoxResponse
import Tests.OnlineBoxProjection
import Mathlib.Tactic

open Set Finset BanditRL BanditRL.OnlineConvex BanditRL.OnlineSubgradientPolicy
open scoped InnerProductSpace
noncomputable section
namespace Tests.OnlineBoxLinearCanary

open BanditRL.OnlineAdaGrad Tests.OnlineBoxPathCanary Tests.OnlineBoxResponseCanary Tests.OnlineBoxProjectionCanary

theorem negative_support (z : ℝ) :
    -2 ∈ SourceSubdifferential (fun y : ℝ => (((-2)*y : ℝ) : EReal)) z :=
  axis_linear_support (-2) z

theorem empty_horizon (r : ℕ → ℝ) :
    (∑ t ∈ range 0, r t * ((0:ℝ) - 1)) ≤
      Real.sqrt 2 * (1-0) * Real.sqrt (∑ j ∈ range 0, (r j)^2) := by
  simp

theorem idle_run (T : ℕ) :
    (∑ _t ∈ range T, (0:ℝ) * ((1:ℝ)/2 - 1)) ≤
      Real.sqrt 2 * (1-0) * Real.sqrt (∑ _j ∈ range T, (0:ℝ)^2) := by
  exact axis_linear_regret 0 1 zero_le_one (fun _ => 0) (1/2) (fun _ => 1/2)
    (by norm_num) rfl (by simp) 1 (by norm_num) T

theorem vacuous_axes (g : ℕ → EuclideanSpace ℝ (Fin 0)) (T : ℕ) :
    (∑ t ∈ range T, inner ℝ (g t) (boxPath 0 0 0 g t - 0)) ≤ 0 := by
  simpa using box_linear_regret 0 0 0 g (fun i => Fin.elim0 i) 0 (fun i => Fin.elim0 i) T

theorem genuine_box (T : ℕ) :
    (∑ t ∈ range T, inner ℝ (signal 1 t) (boxPath low high (level (1/2)) (signal 1) t - 0)) ≤
      Real.sqrt 2 * ∑ i, (high i - low i) * Real.sqrt (∑ j ∈ range T, (signal 1 j i)^2) :=
  box_linear_regret low high _ (signal 1) midpoint 0 (by simp [low,high]) T

end Tests.OnlineBoxLinearCanary

import BanditRLProof.OnlineNewtonStability
import Tests.OnlineNewtonChoice
import Tests.OnlineNewtonPath

namespace Tests.OnlineNewtonStabilityCanary

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder
open Tests.OnlineNewtonChoiceCanary
open Tests.OnlineNewtonPathCanary

theorem restricted_growth_empty
    {p F : (EuclideanSpace ℝ (Fin 0)) → ℝ} {V : Set (EuclideanSpace ℝ (Fin 0))} {μ : ℝ}
    (hc : normCurvature p (fun z => (F z : EReal)) V μ)
    {x y : (EuclideanSpace ℝ (Fin 0))} (hx : x ∈ V) (hy : y ∈ V) (g : (EuclideanSpace ℝ (Fin 0)))
    (hs : ∀ z ∈ V, F x + inner ℝ g (z-x) ≤ F z) :
    F x + inner ℝ g (y-x) + μ/2 * p (y-x)^2 ≤ F y :=
  norm_support_growth (E := EuclideanSpace ℝ (Fin 0)) hc hx hy g hs

theorem restricted_growth_plane
    {p F : (EuclideanSpace ℝ (Fin 2)) → ℝ} {V : Set (EuclideanSpace ℝ (Fin 2))} {μ : ℝ}
    (hc : normCurvature p (fun z => (F z : EReal)) V μ)
    {x y : (EuclideanSpace ℝ (Fin 2))} (hx : x ∈ V) (hy : y ∈ V) (g : (EuclideanSpace ℝ (Fin 2)))
    (hs : ∀ z ∈ V, F x + inner ℝ g (z-x) ≤ F z) :
    F x + inner ℝ g (y-x) + μ/2 * p (y-x)^2 ≤ F y :=
  norm_support_growth (E := EuclideanSpace ℝ (Fin 2)) hc hx hy g hs

theorem supported_step_empty
    (V : Set (EuclideanSpace ℝ (Fin 0))) (ρ : ℝ)
    (A : ℕ → Matrix (Fin 0) (Fin 0) ℝ) (x g : ℕ → EuclideanSpace ℝ (Fin 0)) (T : ℕ)
    (hx : play V (fun _ => newtonPenalty ρ) (fun i z => (newtonLoss A x g i z : EReal)) x T)
    (i : ℕ) (hi : i < T) (y : EuclideanSpace ℝ (Fin 0)) (hy : y ∈ V) :
    newtonPrefix ρ A x g (i+1) (x i) + inner ℝ (g i) (y-x i) ≤ newtonPrefix ρ A x g (i+1) y :=
  newton_point_support (ι := Fin 0) V ρ A x g T hx i hi y hy

theorem supported_step_plane
    (V : Set (EuclideanSpace ℝ (Fin 2))) (ρ : ℝ)
    (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (x g : ℕ → EuclideanSpace ℝ (Fin 2)) (T : ℕ)
    (hx : play V (fun _ => newtonPenalty ρ) (fun i z => (newtonLoss A x g i z : EReal)) x T)
    (i : ℕ) (hi : i < T) (y : EuclideanSpace ℝ (Fin 2)) (hy : y ∈ V) :
    newtonPrefix ρ A x g (i+1) (x i) + inner ℝ (g i) (y-x i) ≤ newtonPrefix ρ A x g (i+1) y :=
  newton_point_support (ι := Fin 2) V ρ A x g T hx i hi y hy

theorem step_gain_empty
    (V : Set (EuclideanSpace ℝ (Fin 0))) (hv : Convex ℝ V) {ρ : ℝ} (hρ : 0 < ρ)
    (A : ℕ → Matrix (Fin 0) (Fin 0) ℝ) (x g : ℕ → EuclideanSpace ℝ (Fin 0)) (T : ℕ)
    (hA : ∀ i < T, (A i).PosSemidef) (hx : play V (fun _ => newtonPenalty ρ) (fun i z => (newtonLoss A x g i z : EReal)) x T)
    (i : ℕ) (hi : i < T) (y : EuclideanSpace ℝ (Fin 0)) (hy : y ∈ V) :
    newtonPrefix ρ A x g (i+1) (x i) + inner ℝ (g i) (y-x i) +
      1/2 * matrixNorm (newtonMatrix ρ A (i+1)) (y-x i)^2 ≤ newtonPrefix ρ A x g (i+1) y :=
  newton_step_growth (ι := Fin 0) V hv hρ A x g T hA hx i hi y hy

theorem step_gain_plane
    (V : Set (EuclideanSpace ℝ (Fin 2))) (hv : Convex ℝ V) {ρ : ℝ} (hρ : 0 < ρ)
    (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (x g : ℕ → EuclideanSpace ℝ (Fin 2)) (T : ℕ)
    (hA : ∀ i < T, (A i).PosSemidef) (hx : play V (fun _ => newtonPenalty ρ) (fun i z => (newtonLoss A x g i z : EReal)) x T)
    (i : ℕ) (hi : i < T) (y : EuclideanSpace ℝ (Fin 2)) (hy : y ∈ V) :
    newtonPrefix ρ A x g (i+1) (x i) + inner ℝ (g i) (y-x i) +
      1/2 * matrixNorm (newtonMatrix ρ A (i+1)) (y-x i)^2 ≤ newtonPrefix ρ A x g (i+1) y :=
  newton_step_growth (ι := Fin 2) V hv hρ A x g T hA hx i hi y hy

theorem round_charge_empty
    (V : Set (EuclideanSpace ℝ (Fin 0))) (hv : Convex ℝ V) {ρ : ℝ} (hρ : 0 < ρ)
    (A : ℕ → Matrix (Fin 0) (Fin 0) ℝ) (x g : ℕ → EuclideanSpace ℝ (Fin 0)) (T : ℕ)
    (hA : ∀ i < T, (A i).PosSemidef) (hx : play V (fun _ => newtonPenalty ρ) (fun i z => (newtonLoss A x g i z : EReal)) x T)
    (i : ℕ) (hi : i < T) (y : EuclideanSpace ℝ (Fin 0)) (hy : y ∈ V) :
    newtonPrefix ρ A x g i (x i) - newtonPrefix ρ A x g (i+1) y + newtonLoss A x g i (x i) ≤
      1/2 * matrixNorm (newtonMatrix ρ A (i+1))⁻¹ (g i)^2 :=
  newton_stability (ι := Fin 0) V hv hρ A x g T hA hx i hi y hy

theorem round_charge_plane
    (V : Set (EuclideanSpace ℝ (Fin 2))) (hv : Convex ℝ V) {ρ : ℝ} (hρ : 0 < ρ)
    (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (x g : ℕ → EuclideanSpace ℝ (Fin 2)) (T : ℕ)
    (hA : ∀ i < T, (A i).PosSemidef) (hx : play V (fun _ => newtonPenalty ρ) (fun i z => (newtonLoss A x g i z : EReal)) x T)
    (i : ℕ) (hi : i < T) (y : EuclideanSpace ℝ (Fin 2)) (hy : y ∈ V) :
    newtonPrefix ρ A x g i (x i) - newtonPrefix ρ A x g (i+1) y + newtonLoss A x g i (x i) ≤
      1/2 * matrixNorm (newtonMatrix ρ A (i+1))⁻¹ (g i)^2 :=
  newton_stability (ι := Fin 2) V hv hρ A x g T hA hx i hi y hy

end Tests.OnlineNewtonStabilityCanary

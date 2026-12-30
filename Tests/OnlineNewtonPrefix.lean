import BanditRLProof.OnlineNewtonPrefix
import Tests.OnlineLocalMatrix
import Tests.OnlineMatrixSurrogate
import Tests.OnlineNewtonGeometry

namespace Tests.OnlineNewtonPrefixCanary

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder
open Tests.OnlineLocalMatrixCanary
open Tests.OnlineMatrixSurrogateCanary
open Tests.OnlineNewtonGeometryCanary

theorem expansion_empty
    {ρ : ℝ} (hρ : 0 < ρ) (A : ℕ → Matrix (Fin 0) (Fin 0) ℝ) (t : ℕ)
    (hA : ∀ i < t, (A i).PosSemidef) (z : EuclideanSpace ℝ (Fin 0)) :
    matrixNorm (newtonMatrix ρ A t) z^2 =
      ρ * ‖z‖^2 + ∑ i ∈ range t, matrixNorm (A i) z^2 :=
  newton_square (ι := Fin 0) hρ A t hA z

theorem expansion_plane
    {ρ : ℝ} (hρ : 0 < ρ) (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℕ)
    (hA : ∀ i < t, (A i).PosSemidef) (z : EuclideanSpace ℝ (Fin 2)) :
    matrixNorm (newtonMatrix ρ A t) z^2 =
      ρ * ‖z‖^2 + ∑ i ∈ range t, matrixNorm (A i) z^2 :=
  newton_square (ι := Fin 2) hρ A t hA z

theorem prefix_step_empty
    (ρ : ℝ) (A : ℕ → Matrix (Fin 0) (Fin 0) ℝ) (t : ℕ)
    (x g : ℕ → EuclideanSpace ℝ (Fin 0)) (z : EuclideanSpace ℝ (Fin 0)) :
    newtonPrefix ρ A x g (t+1) z = newtonPrefix ρ A x g t z + matrixModel (A t) (x t) (g t) z :=
  newton_prefix_succ (ι := Fin 0) ρ A t x g z

theorem prefix_step_plane
    (ρ : ℝ) (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℕ)
    (x g : ℕ → EuclideanSpace ℝ (Fin 2)) (z : EuclideanSpace ℝ (Fin 2)) :
    newtonPrefix ρ A x g (t+1) z = newtonPrefix ρ A x g t z + matrixModel (A t) (x t) (g t) z :=
  newton_prefix_succ (ι := Fin 2) ρ A t x g z

theorem prefix_chord_empty
    {ρ : ℝ} (hρ : 0 < ρ) (A : ℕ → Matrix (Fin 0) (Fin 0) ℝ) (t : ℕ)
    (hA : ∀ i < t, (A i).PosSemidef)
    (x g : ℕ → EuclideanSpace ℝ (Fin 0))
    (p q : EuclideanSpace ℝ (Fin 0)) (a b : ℝ) (hab : a+b=1) :
    newtonPrefix ρ A x g t (a • p+b • q) =
      a * newtonPrefix ρ A x g t p + b * newtonPrefix ρ A x g t q -
        a*b*matrixNorm (newtonMatrix ρ A t) (p-q)^2/2 :=
  newton_prefix_chord (ι := Fin 0) hρ A t hA x g p q a b hab

theorem prefix_chord_plane
    {ρ : ℝ} (hρ : 0 < ρ) (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℕ)
    (hA : ∀ i < t, (A i).PosSemidef)
    (x g : ℕ → EuclideanSpace ℝ (Fin 2))
    (p q : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (hab : a+b=1) :
    newtonPrefix ρ A x g t (a • p+b • q) =
      a * newtonPrefix ρ A x g t p + b * newtonPrefix ρ A x g t q -
        a*b*matrixNorm (newtonMatrix ρ A t) (p-q)^2/2 :=
  newton_prefix_chord (ι := Fin 2) hρ A t hA x g p q a b hab

theorem prefix_curvature_empty
    {ρ : ℝ} (hρ : 0 < ρ) (A : ℕ → Matrix (Fin 0) (Fin 0) ℝ) (t : ℕ)
    (hA : ∀ i < t, (A i).PosSemidef)
    (x g : ℕ → EuclideanSpace ℝ (Fin 0)) (V : Set (EuclideanSpace ℝ (Fin 0))) (hV : Convex ℝ V) :
    normCurvature (fun z : EuclideanSpace ℝ (Fin 0) => matrixNorm (newtonMatrix ρ A t) z)
      (fun z => (newtonPrefix ρ A x g t z : EReal)) V 1 :=
  newton_prefix_curvature (ι := Fin 0) hρ A t hA x g V hV

theorem prefix_curvature_plane
    {ρ : ℝ} (hρ : 0 < ρ) (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℕ)
    (hA : ∀ i < t, (A i).PosSemidef)
    (x g : ℕ → EuclideanSpace ℝ (Fin 2)) (V : Set (EuclideanSpace ℝ (Fin 2))) (hV : Convex ℝ V) :
    normCurvature (fun z : EuclideanSpace ℝ (Fin 2) => matrixNorm (newtonMatrix ρ A t) z)
      (fun z => (newtonPrefix ρ A x g t z : EReal)) V 1 :=
  newton_prefix_curvature (ι := Fin 2) hρ A t hA x g V hV

end Tests.OnlineNewtonPrefixCanary

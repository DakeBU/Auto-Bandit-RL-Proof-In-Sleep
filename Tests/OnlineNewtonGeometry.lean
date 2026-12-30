import BanditRLProof.OnlineNewtonGeometry
import Tests.OnlineLocalMatrix
import Tests.OnlineMatrixSurrogate

namespace Tests.OnlineNewtonGeometryCanary

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder
open Tests.OnlineLocalMatrixCanary
open Tests.OnlineMatrixSurrogateCanary

theorem step_empty
    (ρ : ℝ) (A : ℕ → Matrix (Fin 0) (Fin 0) ℝ) (t : ℕ) :
    newtonMatrix ρ A (t+1) = newtonMatrix ρ A t + A t :=
  newton_matrix_succ (ι := Fin 0) ρ A t

theorem step_plane
    (ρ : ℝ) (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℕ) :
    newtonMatrix ρ A (t+1) = newtonMatrix ρ A t + A t :=
  newton_matrix_succ (ι := Fin 2) ρ A t

theorem positive_empty
    {ρ : ℝ} (hρ : 0 < ρ) (A : ℕ → Matrix (Fin 0) (Fin 0) ℝ) (t : ℕ)
    (hA : ∀ i < t, (A i).PosSemidef) :
    (newtonMatrix ρ A t).PosDef :=
  newton_positive (ι := Fin 0) hρ A t hA

theorem positive_plane
    {ρ : ℝ} (hρ : 0 < ρ) (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℕ)
    (hA : ∀ i < t, (A i).PosSemidef) :
    (newtonMatrix ρ A t).PosDef :=
  newton_positive (ι := Fin 2) hρ A t hA

theorem unit_curvature_empty
    (A : Matrix (Fin 0) (Fin 0) ℝ) (hA : A.PosDef) :
    normCurvature (fun z : EuclideanSpace ℝ (Fin 0) => matrixNorm A z)
      (fun z => ((matrixNorm A z^2 / 2 : ℝ) : EReal)) Set.univ 1 :=
  matrix_half_curvature (ι := Fin 0) A hA

theorem unit_curvature_plane
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosDef) :
    normCurvature (fun z : EuclideanSpace ℝ (Fin 2) => matrixNorm A z)
      (fun z => ((matrixNorm A z^2 / 2 : ℝ) : EReal)) Set.univ 1 :=
  matrix_half_curvature (ι := Fin 2) A hA

theorem norm_and_dual_empty
    {ρ : ℝ} (hρ : 0 < ρ) (A : ℕ → Matrix (Fin 0) (Fin 0) ℝ) (t : ℕ)
    (hA : ∀ i < t, (A i).PosSemidef) :
    let S := newtonMatrix ρ A t
    let p := fun z : EuclideanSpace ℝ (Fin 0) => matrixNorm S z
    normLaw p ∧ normCurvature p (fun z => ((p z^2 / 2 : ℝ) : EReal)) Set.univ 1 ∧
      ∀ g, dualSize p g = matrixNorm S⁻¹ g :=
  remark_7_27 (ι := Fin 0) hρ A t hA

theorem norm_and_dual_plane
    {ρ : ℝ} (hρ : 0 < ρ) (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (t : ℕ)
    (hA : ∀ i < t, (A i).PosSemidef) :
    let S := newtonMatrix ρ A t
    let p := fun z : EuclideanSpace ℝ (Fin 2) => matrixNorm S z
    normLaw p ∧ normCurvature p (fun z => ((p z^2 / 2 : ℝ) : EReal)) Set.univ 1 ∧
      ∀ g, dualSize p g = matrixNorm S⁻¹ g :=
  remark_7_27 (ι := Fin 2) hρ A t hA

end Tests.OnlineNewtonGeometryCanary

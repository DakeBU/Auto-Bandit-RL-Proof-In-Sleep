import BanditRLProof.OnlineMatrixSurrogate
import Tests.OnlineLocalMatrix

namespace Tests.OnlineMatrixSurrogateCanary

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder
open Tests.OnlineLocalMatrixCanary

theorem at_center_empty
    (A : Matrix (Fin 0) (Fin 0) ℝ) (x g : EuclideanSpace ℝ (Fin 0)) :
    g ∈ SourceSubdifferential (fun z => (matrixModel A x g z : EReal)) x :=
  matrix_model_support (ι := Fin 0) A x g

theorem at_center_plane
    (A : Matrix (Fin 2) (Fin 2) ℝ) (x g : EuclideanSpace ℝ (Fin 2)) :
    g ∈ SourceSubdifferential (fun z => (matrixModel A x g z : EReal)) x :=
  matrix_model_support (ι := Fin 2) A x g

theorem chord_empty
    (A : Matrix (Fin 0) (Fin 0) ℝ) (hA : A.PosSemidef)
    (p q : EuclideanSpace ℝ (Fin 0)) (a b : ℝ) (hab : a+b=1) :
    matrixNorm A (a • p + b • q)^2 =
      a * matrixNorm A p^2 + b * matrixNorm A q^2 - a*b*matrixNorm A (p-q)^2 :=
  matrix_square_chord (ι := Fin 0) A hA p q a b hab

theorem chord_plane
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosSemidef)
    (p q : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (hab : a+b=1) :
    matrixNorm A (a • p + b • q)^2 =
      a * matrixNorm A p^2 + b * matrixNorm A q^2 - a*b*matrixNorm A (p-q)^2 :=
  matrix_square_chord (ι := Fin 2) A hA p q a b hab

theorem model_chord_empty
    (A : Matrix (Fin 0) (Fin 0) ℝ) (hA : A.PosSemidef) (x g : EuclideanSpace ℝ (Fin 0))
    (p q : EuclideanSpace ℝ (Fin 0)) (a b : ℝ) (hab : a+b=1) :
    matrixModel A x g (a • p+b • q) =
      a * matrixModel A x g p + b * matrixModel A x g q - a*b*matrixNorm A (p-q)^2/2 :=
  matrix_model_chord (ι := Fin 0) A hA x g p q a b hab

theorem model_chord_plane
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosSemidef) (x g : EuclideanSpace ℝ (Fin 2))
    (p q : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (hab : a+b=1) :
    matrixModel A x g (a • p+b • q) =
      a * matrixModel A x g p + b * matrixModel A x g q - a*b*matrixNorm A (p-q)^2/2 :=
  matrix_model_chord (ι := Fin 2) A hA x g p q a b hab

theorem transfer_empty
    (V : Set (EuclideanSpace ℝ (Fin 0))) (f : ℕ → EuclideanSpace ℝ (Fin 0) → EReal)
    (A : ℕ → Matrix (Fin 0) (Fin 0) ℝ) (x g : ℕ → EuclideanSpace ℝ (Fin 0)) (t : ℕ)
    (hf : ∀ i < t, SourceProper (f i) ∧ ∀ y ∈ V, (SourceSubdifferential (f i) y).Nonempty)
    (hl : ∀ i < t, matrixLower V (f i) (x i) (g i) (A i))
    (u : EuclideanSpace ℝ (Fin 0)) (hu : u ∈ V) :
    BanditRL.OnlineLearning.comparatorRegret (fun i z => (f i z).toReal) x u t ≤
      BanditRL.OnlineLearning.comparatorRegret (fun i => matrixModel (A i) (x i) (g i)) x u t :=
  matrix_model_transfer (ι := Fin 0) V f A x g t hf hl u hu

theorem transfer_plane
    (V : Set (EuclideanSpace ℝ (Fin 2))) (f : ℕ → EuclideanSpace ℝ (Fin 2) → EReal)
    (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (x g : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ)
    (hf : ∀ i < t, SourceProper (f i) ∧ ∀ y ∈ V, (SourceSubdifferential (f i) y).Nonempty)
    (hl : ∀ i < t, matrixLower V (f i) (x i) (g i) (A i))
    (u : EuclideanSpace ℝ (Fin 2)) (hu : u ∈ V) :
    BanditRL.OnlineLearning.comparatorRegret (fun i z => (f i z).toReal) x u t ≤
      BanditRL.OnlineLearning.comparatorRegret (fun i => matrixModel (A i) (x i) (g i)) x u t :=
  matrix_model_transfer (ι := Fin 2) V f A x g t hf hl u hu

end Tests.OnlineMatrixSurrogateCanary

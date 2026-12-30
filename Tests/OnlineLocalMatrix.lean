import BanditRLProof.OnlineLocalMatrix

namespace Tests.OnlineLocalMatrixCanary

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder

theorem square_empty
    (A : Matrix (Fin 0) (Fin 0) ℝ) (hA : A.PosSemidef) (x : EuclideanSpace ℝ (Fin 0)) :
    matrixNorm A x ^ 2 = x.ofLp ⬝ᵥ A.mulVec x :=
  semidefinite_square (ι := Fin 0) A hA x

theorem square_plane
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : A.PosSemidef) (x : EuclideanSpace ℝ (Fin 2)) :
    matrixNorm A x ^ 2 = x.ofLp ⬝ᵥ A.mulVec x :=
  semidefinite_square (ι := Fin 2) A hA x

theorem reverse_empty
    (A : Matrix (Fin 0) (Fin 0) ℝ) (x y : EuclideanSpace ℝ (Fin 0)) :
    matrixNorm A (x-y) = matrixNorm A (y-x) :=
  semidefinite_reverse (ι := Fin 0) A x y

theorem reverse_plane
    (A : Matrix (Fin 2) (Fin 2) ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    matrixNorm A (x-y) = matrixNorm A (y-x) :=
  semidefinite_reverse (ι := Fin 2) A x y

theorem lower_empty
    (V : Set (EuclideanSpace ℝ (Fin 0))) (f : EuclideanSpace ℝ (Fin 0) → EReal)
    (hf : SourceProper f) (hs : ∀ y ∈ V, (SourceSubdifferential f y).Nonempty)
    (x g : EuclideanSpace ℝ (Fin 0)) (A : Matrix (Fin 0) (Fin 0) ℝ) :
    matrixLower V f x g A ↔
      x ∈ V ∧ g ∈ SourceSubdifferential f x ∧ A.PosSemidef ∧ ∀ y ∈ V,
      (f x).toReal - (f y).toReal ≤ matrixModel A x g x - matrixModel A x g y :=
  equation_7_10 (ι := Fin 0) V f hf hs x g A

theorem lower_plane
    (V : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → EReal)
    (hf : SourceProper f) (hs : ∀ y ∈ V, (SourceSubdifferential f y).Nonempty)
    (x g : EuclideanSpace ℝ (Fin 2)) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    matrixLower V f x g A ↔
      x ∈ V ∧ g ∈ SourceSubdifferential f x ∧ A.PosSemidef ∧ ∀ y ∈ V,
      (f x).toReal - (f y).toReal ≤ matrixModel A x g x - matrixModel A x g y :=
  equation_7_10 (ι := Fin 2) V f hf hs x g A

theorem zero_witness_empty
    (V : Set (EuclideanSpace ℝ (Fin 0))) (f : EuclideanSpace ℝ (Fin 0) → EReal)
    (x g : EuclideanSpace ℝ (Fin 0)) (hx : x ∈ V) (hg : g ∈ SourceSubdifferential f x) :
    matrixLower V f x g 0 :=
  zero_local_matrix (ι := Fin 0) V f x g hx hg

theorem zero_witness_plane
    (V : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → EReal)
    (x g : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ V) (hg : g ∈ SourceSubdifferential f x) :
    matrixLower V f x g 0 :=
  zero_local_matrix (ι := Fin 2) V f x g hx hg

end Tests.OnlineLocalMatrixCanary

import BanditRLProof.OnlineNewtonChoice

namespace Tests.OnlineNewtonChoiceCanary

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder

theorem prefix_value_empty
    (ρ : ℝ) (A : ℕ → Matrix (Fin 0) (Fin 0) ℝ) (x g : ℕ → EuclideanSpace ℝ (Fin 0))
    (t : ℕ) (z : EuclideanSpace ℝ (Fin 0)) :
    obj (fun _ => newtonPenalty ρ) (fun i w => (newtonLoss A x g i w : EReal)) t z =
      (newtonPrefix ρ A x g t z : EReal) :=
  newton_obj (ι := Fin 0) ρ A x g t z

theorem prefix_value_plane
    (ρ : ℝ) (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (x g : ℕ → EuclideanSpace ℝ (Fin 2))
    (t : ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    obj (fun _ => newtonPenalty ρ) (fun i w => (newtonLoss A x g i w : EReal)) t z =
      (newtonPrefix ρ A x g t z : EReal) :=
  newton_obj (ι := Fin 2) ρ A x g t z

theorem choice_set_empty
    (V : Set (EuclideanSpace ℝ (Fin 0))) (ρ : ℝ)
    (A : ℕ → Matrix (Fin 0) (Fin 0) ℝ) (x g : ℕ → EuclideanSpace ℝ (Fin 0)) (t : ℕ) (z : EuclideanSpace ℝ (Fin 0)) :
    z ∈ choices V (fun _ => newtonPenalty ρ) (fun i z => (newtonLoss A x g i z : EReal)) t ↔
      z ∈ V ∧ IsMinOn (newtonPrefix ρ A x g t) V z :=
  newton_choices (ι := Fin 0) V ρ A x g t z

theorem choice_set_plane
    (V : Set (EuclideanSpace ℝ (Fin 2))) (ρ : ℝ)
    (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (x g : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ) (z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ choices V (fun _ => newtonPenalty ρ) (fun i z => (newtonLoss A x g i z : EReal)) t ↔
      z ∈ V ∧ IsMinOn (newtonPrefix ρ A x g t) V z :=
  newton_choices (ι := Fin 2) V ρ A x g t z

theorem euclidean_strong_empty
    (V : Set (EuclideanSpace ℝ (Fin 0))) (hv : Convex ℝ V) {ρ : ℝ} (hρ : 0 < ρ)
    (A : ℕ → Matrix (Fin 0) (Fin 0) ℝ) (x g : ℕ → EuclideanSpace ℝ (Fin 0)) (T : ℕ)
    (hA : ∀ i < T, (A i).PosSemidef) : StrongConvexOn V ρ (newtonPrefix ρ A x g T) :=
  newton_strong (ι := Fin 0) V hv hρ A x g T hA

theorem euclidean_strong_plane
    (V : Set (EuclideanSpace ℝ (Fin 2))) (hv : Convex ℝ V) {ρ : ℝ} (hρ : 0 < ρ)
    (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (x g : ℕ → EuclideanSpace ℝ (Fin 2)) (T : ℕ)
    (hA : ∀ i < T, (A i).PosSemidef) : StrongConvexOn V ρ (newtonPrefix ρ A x g T) :=
  newton_strong (ι := Fin 2) V hv hρ A x g T hA

theorem decision_exists_empty
    (V : Set (EuclideanSpace ℝ (Fin 0))) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ : ℝ} (hρ : 0 < ρ) (A : ℕ → Matrix (Fin 0) (Fin 0) ℝ) (x g : ℕ → EuclideanSpace ℝ (Fin 0)) (T : ℕ)
    (hA : ∀ i < T, (A i).PosSemidef) : ∃! z, z ∈ V ∧ IsMinOn (newtonPrefix ρ A x g T) V z :=
  newton_argmin (ι := Fin 0) V hn hc hv hρ A x g T hA

theorem decision_exists_plane
    (V : Set (EuclideanSpace ℝ (Fin 2))) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ : ℝ} (hρ : 0 < ρ) (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (x g : ℕ → EuclideanSpace ℝ (Fin 2)) (T : ℕ)
    (hA : ∀ i < T, (A i).PosSemidef) : ∃! z, z ∈ V ∧ IsMinOn (newtonPrefix ρ A x g T) V z :=
  newton_argmin (ι := Fin 2) V hn hc hv hρ A x g T hA

end Tests.OnlineNewtonChoiceCanary

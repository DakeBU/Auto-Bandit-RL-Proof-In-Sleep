import BanditRLProof.OnlineNewtonPath
import Tests.OnlineNewtonChoice

namespace Tests.OnlineNewtonPathCanary

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder
open Tests.OnlineNewtonChoiceCanary

theorem causal_update_empty
    (ρ : ℝ) (A B : ℕ → Matrix (Fin 0) (Fin 0) ℝ) (x g y h : ℕ → EuclideanSpace ℝ (Fin 0)) (t : ℕ)
    (he : ∀ i < t, A i = B i ∧ x i = y i ∧ g i = h i) :
    newtonPrefix ρ A x g t = newtonPrefix ρ B y h t :=
  newton_causal (ι := Fin 0) ρ A B x g y h t he

theorem causal_update_plane
    (ρ : ℝ) (A B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (x g y h : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ)
    (he : ∀ i < t, A i = B i ∧ x i = y i ∧ g i = h i) :
    newtonPrefix ρ A x g t = newtonPrefix ρ B y h t :=
  newton_causal (ι := Fin 2) ρ A B x g y h t he

theorem append_one_empty
    (V : Set (EuclideanSpace ℝ (Fin 0))) (ρ : ℝ)
    (C : ℕ → EuclideanSpace ℝ (Fin 0) → Matrix (Fin 0) (Fin 0) ℝ) (G : ℕ → EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0))
    (x : ℕ → EuclideanSpace ℝ (Fin 0)) (t : ℕ)
    (ht : play V (fun _ => newtonPenalty ρ)
      (fun i z => (matrixModel (C i (x i)) (x i) (G i (x i)) z : EReal)) x t)
    (p : EuclideanSpace ℝ (Fin 0)) (hp : p ∈ V)
    (hm : IsMinOn (newtonPrefix ρ (fun i => C i (x i)) x (fun i => G i (x i)) t) V p) :
    let y := Function.update x t p
    play V (fun _ => newtonPenalty ρ)
      (fun i z => (matrixModel (C i (y i)) (y i) (G i (y i)) z : EReal)) y (t+1) :=
  newton_append (ι := Fin 0) V ρ C G x t ht p hp hm

theorem append_one_plane
    (V : Set (EuclideanSpace ℝ (Fin 2))) (ρ : ℝ)
    (C : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) (G : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ)
    (ht : play V (fun _ => newtonPenalty ρ)
      (fun i z => (matrixModel (C i (x i)) (x i) (G i (x i)) z : EReal)) x t)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ V)
    (hm : IsMinOn (newtonPrefix ρ (fun i => C i (x i)) x (fun i => G i (x i)) t) V p) :
    let y := Function.update x t p
    play V (fun _ => newtonPenalty ρ)
      (fun i z => (matrixModel (C i (y i)) (y i) (G i (y i)) z : EReal)) y (t+1) :=
  newton_append (ι := Fin 2) V ρ C G x t ht p hp hm

theorem path_exists_empty
    (V : Set (EuclideanSpace ℝ (Fin 0))) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ : ℝ} (hρ : 0 < ρ)
    (C : ℕ → EuclideanSpace ℝ (Fin 0) → Matrix (Fin 0) (Fin 0) ℝ) (G : ℕ → EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0))
    (T : ℕ) (hC : ∀ i < T, ∀ z ∈ V, (C i z).PosSemidef) :
    ∃ x, play V (fun _ => newtonPenalty ρ)
      (fun i z => (matrixModel (C i (x i)) (x i) (G i (x i)) z : EReal)) x T :=
  newton_generate (ι := Fin 0) V hn hc hv hρ C G T hC

theorem path_exists_plane
    (V : Set (EuclideanSpace ℝ (Fin 2))) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ : ℝ} (hρ : 0 < ρ)
    (C : ℕ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) (G : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (T : ℕ) (hC : ∀ i < T, ∀ z ∈ V, (C i z).PosSemidef) :
    ∃ x, play V (fun _ => newtonPenalty ρ)
      (fun i z => (matrixModel (C i (x i)) (x i) (G i (x i)) z : EReal)) x T :=
  newton_generate (ι := Fin 2) V hn hc hv hρ C G T hC

theorem initial_charge_empty
    (V : Set (EuclideanSpace ℝ (Fin 0))) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ : ℝ} (hρ : 0 < ρ) (A : ℕ → Matrix (Fin 0) (Fin 0) ℝ) (x g : ℕ → EuclideanSpace ℝ (Fin 0)) (T : ℕ)
    (hx : play V (fun _ => newtonPenalty ρ) (fun i z => (newtonLoss A x g i z : EReal)) x T) :
    ∃ b, IsLeast (newtonPenalty ρ '' V) b ∧ (0 < T → newtonPenalty ρ (x 0) = b) :=
  newton_initial (ι := Fin 0) V hn hc hv hρ A x g T hx

theorem initial_charge_plane
    (V : Set (EuclideanSpace ℝ (Fin 2))) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ : ℝ} (hρ : 0 < ρ) (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (x g : ℕ → EuclideanSpace ℝ (Fin 2)) (T : ℕ)
    (hx : play V (fun _ => newtonPenalty ρ) (fun i z => (newtonLoss A x g i z : EReal)) x T) :
    ∃ b, IsLeast (newtonPenalty ρ '' V) b ∧ (0 < T → newtonPenalty ρ (x 0) = b) :=
  newton_initial (ι := Fin 2) V hn hc hv hρ A x g T hx

end Tests.OnlineNewtonPathCanary

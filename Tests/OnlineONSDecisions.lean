import BanditRLProof.OnlineONSDecisions
import Tests.OnlineONSMatrix
import Tests.OnlineONSCurvature

namespace Tests.OnlineONSDecisionsCanary

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder
open Tests.OnlineONSMatrixCanary
open Tests.OnlineONSCurvatureCanary

theorem prefix_identity_empty
    (ρ : ℝ) {μ : ℝ} (hμ : 0 < μ) (x g : ℕ → EuclideanSpace ℝ (Fin 0)) (t : ℕ) :
    onsPrefix ρ μ x g t = newtonPrefix ρ (fun i => onsIncrement μ (g i)) x g t :=
  @ons_objective (Fin 0) _ _ ρ μ hμ x g t

theorem prefix_identity_plane
    (ρ : ℝ) {μ : ℝ} (hμ : 0 < μ) (x g : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    onsPrefix ρ μ x g t = newtonPrefix ρ (fun i => onsIncrement μ (g i)) x g t :=
  @ons_objective (Fin 2) _ _ ρ μ hμ x g t

theorem choices_match_empty
    (V : Set (EuclideanSpace ℝ (Fin 0))) (ρ : ℝ) {μ : ℝ} (hμ : 0 < μ)
    (x g : ℕ → EuclideanSpace ℝ (Fin 0)) (T : ℕ) :
    onsDecisions V ρ μ x g T ↔ play V (fun _ => newtonPenalty ρ)
      (fun i z => (newtonLoss (fun i => onsIncrement μ (g i)) x g i z : EReal)) x T :=
  @ons_play (Fin 0) _ _ V ρ μ hμ x g T

theorem choices_match_plane
    (V : Set (EuclideanSpace ℝ (Fin 2))) (ρ : ℝ) {μ : ℝ} (hμ : 0 < μ)
    (x g : ℕ → EuclideanSpace ℝ (Fin 2)) (T : ℕ) :
    onsDecisions V ρ μ x g T ↔ play V (fun _ => newtonPenalty ρ)
      (fun i z => (newtonLoss (fun i => onsIncrement μ (g i)) x g i z : EReal)) x T :=
  @ons_play (Fin 2) _ _ V ρ μ hμ x g T

theorem minimizer_exists_empty
    (V : Set (EuclideanSpace ℝ (Fin 0))) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (x g : ℕ → EuclideanSpace ℝ (Fin 0)) (t : ℕ) :
    ∃! z, z ∈ V ∧ IsMinOn (onsPrefix ρ μ x g t) V z :=
  @ons_argmin (Fin 0) _ _ V hn hc hv ρ μ hρ hμ x g t

theorem minimizer_exists_plane
    (V : Set (EuclideanSpace ℝ (Fin 2))) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (x g : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    ∃! z, z ∈ V ∧ IsMinOn (onsPrefix ρ μ x g t) V z :=
  @ons_argmin (Fin 2) _ _ V hn hc hv ρ μ hρ hμ x g t

theorem strict_history_empty
    (ρ : ℝ) {μ : ℝ} (hμ : 0 < μ) (x g y k : ℕ → EuclideanSpace ℝ (Fin 0)) (t : ℕ)
    (he : ∀ i < t, x i = y i ∧ g i = k i) :
    onsPrefix ρ μ x g t = onsPrefix ρ μ y k t :=
  @ons_causal (Fin 0) _ _ ρ μ hμ x g y k t he

theorem strict_history_plane
    (ρ : ℝ) {μ : ℝ} (hμ : 0 < μ) (x g y k : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ)
    (he : ∀ i < t, x i = y i ∧ g i = k i) :
    onsPrefix ρ μ x g t = onsPrefix ρ μ y k t :=
  @ons_causal (Fin 2) _ _ ρ μ hμ x g y k t he

end Tests.OnlineONSDecisionsCanary

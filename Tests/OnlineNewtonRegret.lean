import BanditRLProof.OnlineNewtonRegret
import Tests.OnlineNewtonChoice
import Tests.OnlineNewtonPath
import Tests.OnlineNewtonStability

namespace Tests.OnlineNewtonRegretCanary

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder
open Tests.OnlineNewtonChoiceCanary
open Tests.OnlineNewtonPathCanary
open Tests.OnlineNewtonStabilityCanary

theorem exact_gap_empty
    (A : ℕ → Matrix (Fin 0) (Fin 0) ℝ) (x g : ℕ → EuclideanSpace ℝ (Fin 0)) (T : ℕ)
    (u : EuclideanSpace ℝ (Fin 0)) :
    BanditRL.OnlineLearning.comparatorRegret (newtonLoss A x g) x u T = (∑ i ∈ range T, (inner ℝ (g i) (x i-u) - matrixNorm (A i) (u-x i)^2 / 2)) :=
  newton_model_gap (ι := Fin 0) A x g T u

theorem exact_gap_plane
    (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (x g : ℕ → EuclideanSpace ℝ (Fin 2)) (T : ℕ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    BanditRL.OnlineLearning.comparatorRegret (newtonLoss A x g) x u T = (∑ i ∈ range T, (inner ℝ (g i) (x i-u) - matrixNorm (A i) (u-x i)^2 / 2)) :=
  newton_model_gap (ι := Fin 2) A x g T u

theorem telescoping_empty
    (V : Set (EuclideanSpace ℝ (Fin 0))) (ψ : (EuclideanSpace ℝ (Fin 0)) → ℝ) (ℓ : ℕ → (EuclideanSpace ℝ (Fin 0)) → ℝ) (x : ℕ → (EuclideanSpace ℝ (Fin 0))) (T : ℕ) (b : ℝ)
    (hb : IsLeast (ψ '' V) b) (hi : 0 < T → ψ (x 0) = b)
    (hx : ∀ i < T, x i ∈ V) (c : ℕ → ℝ)
    (hs : ∀ i < T, ∀ y ∈ V,
      (ψ (x i) + ∑ j ∈ range i, ℓ j (x i)) - (ψ y + ∑ j ∈ range (i+1), ℓ j y) +
        ℓ i (x i) ≤ c i) (u : (EuclideanSpace ℝ (Fin 0))) (hu : u ∈ V) :
    BanditRL.OnlineLearning.comparatorRegret ℓ x u T ≤ ψ u - b + ∑ i ∈ range T, c i :=
  regularized_chain (X := EuclideanSpace ℝ (Fin 0)) V ψ ℓ x T b hb hi hx c hs u hu

theorem telescoping_plane
    (V : Set (EuclideanSpace ℝ (Fin 2))) (ψ : (EuclideanSpace ℝ (Fin 2)) → ℝ) (ℓ : ℕ → (EuclideanSpace ℝ (Fin 2)) → ℝ) (x : ℕ → (EuclideanSpace ℝ (Fin 2))) (T : ℕ) (b : ℝ)
    (hb : IsLeast (ψ '' V) b) (hi : 0 < T → ψ (x 0) = b)
    (hx : ∀ i < T, x i ∈ V) (c : ℕ → ℝ)
    (hs : ∀ i < T, ∀ y ∈ V,
      (ψ (x i) + ∑ j ∈ range i, ℓ j (x i)) - (ψ y + ∑ j ∈ range (i+1), ℓ j y) +
        ℓ i (x i) ≤ c i) (u : (EuclideanSpace ℝ (Fin 2))) (hu : u ∈ V) :
    BanditRL.OnlineLearning.comparatorRegret ℓ x u T ≤ ψ u - b + ∑ i ∈ range T, c i :=
  regularized_chain (X := EuclideanSpace ℝ (Fin 2)) V ψ ℓ x T b hb hi hx c hs u hu

theorem model_bound_empty
    (V : Set (EuclideanSpace ℝ (Fin 0))) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ : ℝ} (hρ : 0 < ρ) (A : ℕ → Matrix (Fin 0) (Fin 0) ℝ) (x g : ℕ → EuclideanSpace ℝ (Fin 0)) (T : ℕ)
    (hA : ∀ i < T, (A i).PosSemidef) (hx : play V (fun _ => newtonPenalty ρ) (fun i z => (newtonLoss A x g i z : EReal)) x T) :
    ∃ b, IsLeast (newtonPenalty ρ '' V) b ∧ ∀ u ∈ V,
      BanditRL.OnlineLearning.comparatorRegret (newtonLoss A x g) x u T ≤
        newtonPenalty ρ u - b + 1/2 * ∑ i ∈ range T, matrixNorm (newtonMatrix ρ A (i+1))⁻¹ (g i)^2 :=
  newton_regret (ι := Fin 0) V hn hc hv hρ A x g T hA hx

theorem model_bound_plane
    (V : Set (EuclideanSpace ℝ (Fin 2))) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ : ℝ} (hρ : 0 < ρ) (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (x g : ℕ → EuclideanSpace ℝ (Fin 2)) (T : ℕ)
    (hA : ∀ i < T, (A i).PosSemidef) (hx : play V (fun _ => newtonPenalty ρ) (fun i z => (newtonLoss A x g i z : EReal)) x T) :
    ∃ b, IsLeast (newtonPenalty ρ '' V) b ∧ ∀ u ∈ V,
      BanditRL.OnlineLearning.comparatorRegret (newtonLoss A x g) x u T ≤
        newtonPenalty ρ u - b + 1/2 * ∑ i ∈ range T, matrixNorm (newtonMatrix ρ A (i+1))⁻¹ (g i)^2 :=
  newton_regret (ι := Fin 2) V hn hc hv hρ A x g T hA hx

theorem actual_bound_empty
    (V : Set (EuclideanSpace ℝ (Fin 0))) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ : ℝ} (hρ : 0 < ρ) (f : ℕ → EuclideanSpace ℝ (Fin 0) → EReal)
    (A : ℕ → Matrix (Fin 0) (Fin 0) ℝ) (x g : ℕ → EuclideanSpace ℝ (Fin 0)) (T : ℕ)
    (hf : ∀ i < T, SourceProper (f i) ∧ ∀ z ∈ V, (SourceSubdifferential (f i) z).Nonempty)
    (hl : ∀ i < T, matrixLower V (f i) (x i) (g i) (A i))
    (hx : play V (fun _ => newtonPenalty ρ) (fun i z => (newtonLoss A x g i z : EReal)) x T) :
    ∃ b, IsLeast (newtonPenalty ρ '' V) b ∧ ∀ u ∈ V,
      BanditRL.OnlineLearning.comparatorRegret (fun i z => (f i z).toReal) x u T ≤
        (∑ i ∈ range T, (inner ℝ (g i) (x i-u) - matrixNorm (A i) (u-x i)^2 / 2)) ∧
      (∑ i ∈ range T, (inner ℝ (g i) (x i-u) - matrixNorm (A i) (u-x i)^2 / 2)) =
        BanditRL.OnlineLearning.comparatorRegret (newtonLoss A x g) x u T ∧
      BanditRL.OnlineLearning.comparatorRegret (newtonLoss A x g) x u T ≤
        newtonPenalty ρ u - b + 1/2 * ∑ i ∈ range T, matrixNorm (newtonMatrix ρ A (i+1))⁻¹ (g i)^2 :=
  equation_7_11 (ι := Fin 0) V hn hc hv hρ f A x g T hf hl hx

theorem actual_bound_plane
    (V : Set (EuclideanSpace ℝ (Fin 2))) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ : ℝ} (hρ : 0 < ρ) (f : ℕ → EuclideanSpace ℝ (Fin 2) → EReal)
    (A : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (x g : ℕ → EuclideanSpace ℝ (Fin 2)) (T : ℕ)
    (hf : ∀ i < T, SourceProper (f i) ∧ ∀ z ∈ V, (SourceSubdifferential (f i) z).Nonempty)
    (hl : ∀ i < T, matrixLower V (f i) (x i) (g i) (A i))
    (hx : play V (fun _ => newtonPenalty ρ) (fun i z => (newtonLoss A x g i z : EReal)) x T) :
    ∃ b, IsLeast (newtonPenalty ρ '' V) b ∧ ∀ u ∈ V,
      BanditRL.OnlineLearning.comparatorRegret (fun i z => (f i z).toReal) x u T ≤
        (∑ i ∈ range T, (inner ℝ (g i) (x i-u) - matrixNorm (A i) (u-x i)^2 / 2)) ∧
      (∑ i ∈ range T, (inner ℝ (g i) (x i-u) - matrixNorm (A i) (u-x i)^2 / 2)) =
        BanditRL.OnlineLearning.comparatorRegret (newtonLoss A x g) x u T ∧
      BanditRL.OnlineLearning.comparatorRegret (newtonLoss A x g) x u T ≤
        newtonPenalty ρ u - b + 1/2 * ∑ i ∈ range T, matrixNorm (newtonMatrix ρ A (i+1))⁻¹ (g i)^2 :=
  equation_7_11 (ι := Fin 2) V hn hc hv hρ f A x g T hf hl hx

end Tests.OnlineNewtonRegretCanary

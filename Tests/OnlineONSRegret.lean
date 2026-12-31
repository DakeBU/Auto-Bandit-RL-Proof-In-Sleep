import BanditRLProof.OnlineONSRegret
import Tests.OnlineSlopeTrace
import Tests.OnlineSpectralMean
import Tests.OnlineSlopeDimension

namespace Tests.OnlineONSRegretCanary

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder
open Tests.OnlineSlopeTraceCanary
open Tests.OnlineSpectralMeanCanary
open Tests.OnlineSlopeDimensionCanary

theorem verify_ons_spectral_regret_line
    (V : Set (EuclideanSpace ℝ (Fin 1))) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (f : ℕ → EuclideanSpace ℝ (Fin 1) → EReal) (x g : ℕ → EuclideanSpace ℝ (Fin 1)) (T : ℕ)
    (hf : ∀ i < T, SourceProper (f i) ∧ ∀ z ∈ V, (SourceSubdifferential (f i) z).Nonempty)
    (hL : ∀ i < T, directionalGrowth V (f i) μ)
    (hx : onsDecisions V ρ μ x g T) (hg : ∀ i < T, g i ∈ SourceSubdifferential (f i) (x i)) :
    ∃ b, IsLeast (newtonPenalty ρ '' V) b ∧ ∀ u ∈ V,
      BanditRL.OnlineLearning.comparatorRegret (fun i z => (f i z).toReal) x u T ≤
        newtonPenalty ρ u - b + 1 / (2 * μ) * slopeLogSum ρ μ g T :=
  @ons_spectral_regret (Fin 1) _ _ V hn hc hv ρ μ hρ hμ f x g T hf hL hx hg

theorem verify_ons_spectral_regret_plane
    (V : Set (EuclideanSpace ℝ (Fin 2))) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (f : ℕ → EuclideanSpace ℝ (Fin 2) → EReal) (x g : ℕ → EuclideanSpace ℝ (Fin 2)) (T : ℕ)
    (hf : ∀ i < T, SourceProper (f i) ∧ ∀ z ∈ V, (SourceSubdifferential (f i) z).Nonempty)
    (hL : ∀ i < T, directionalGrowth V (f i) μ)
    (hx : onsDecisions V ρ μ x g T) (hg : ∀ i < T, g i ∈ SourceSubdifferential (f i) (x i)) :
    ∃ b, IsLeast (newtonPenalty ρ '' V) b ∧ ∀ u ∈ V,
      BanditRL.OnlineLearning.comparatorRegret (fun i z => (f i z).toReal) x u T ≤
        newtonPenalty ρ u - b + 1 / (2 * μ) * slopeLogSum ρ μ g T :=
  @ons_spectral_regret (Fin 2) _ _ V hn hc hv ρ μ hρ hμ f x g T hf hL hx hg

theorem verify_ons_energy_regret_line
    (V : Set (EuclideanSpace ℝ (Fin 1))) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (f : ℕ → EuclideanSpace ℝ (Fin 1) → EReal) (x g : ℕ → EuclideanSpace ℝ (Fin 1)) (T : ℕ)
    (hf : ∀ i < T, SourceProper (f i) ∧ ∀ z ∈ V, (SourceSubdifferential (f i) z).Nonempty)
    (hL : ∀ i < T, directionalGrowth V (f i) μ)
    (hx : onsDecisions V ρ μ x g T) (hg : ∀ i < T, g i ∈ SourceSubdifferential (f i) (x i)) :
    ∃ b, IsLeast (newtonPenalty ρ '' V) b ∧ ∀ u ∈ V,
      BanditRL.OnlineLearning.comparatorRegret (fun i z => (f i z).toReal) x u T ≤
        newtonPenalty ρ u - b + 1 / (2 * ρ) * (∑ i ∈ range T, ‖g i‖^2) :=
  @ons_energy_regret (Fin 1) _ _ V hn hc hv ρ μ hρ hμ f x g T hf hL hx hg

theorem verify_ons_energy_regret_plane
    (V : Set (EuclideanSpace ℝ (Fin 2))) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (f : ℕ → EuclideanSpace ℝ (Fin 2) → EReal) (x g : ℕ → EuclideanSpace ℝ (Fin 2)) (T : ℕ)
    (hf : ∀ i < T, SourceProper (f i) ∧ ∀ z ∈ V, (SourceSubdifferential (f i) z).Nonempty)
    (hL : ∀ i < T, directionalGrowth V (f i) μ)
    (hx : onsDecisions V ρ μ x g T) (hg : ∀ i < T, g i ∈ SourceSubdifferential (f i) (x i)) :
    ∃ b, IsLeast (newtonPenalty ρ '' V) b ∧ ∀ u ∈ V,
      BanditRL.OnlineLearning.comparatorRegret (fun i z => (f i z).toReal) x u T ≤
        newtonPenalty ρ u - b + 1 / (2 * ρ) * (∑ i ∈ range T, ‖g i‖^2) :=
  @ons_energy_regret (Fin 2) _ _ V hn hc hv ρ μ hρ hμ f x g T hf hL hx hg

theorem verify_ons_dimension_regret_line
    (V : Set (EuclideanSpace ℝ (Fin 1))) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (f : ℕ → EuclideanSpace ℝ (Fin 1) → EReal) (x g : ℕ → EuclideanSpace ℝ (Fin 1)) (T : ℕ)
    (hf : ∀ i < T, SourceProper (f i) ∧ ∀ z ∈ V, (SourceSubdifferential (f i) z).Nonempty)
    (hL : ∀ i < T, directionalGrowth V (f i) μ)
    (hx : onsDecisions V ρ μ x g T) (hg : ∀ i < T, g i ∈ SourceSubdifferential (f i) (x i))
    (hd : 0 < Fintype.card (Fin 1)) {L : ℝ} (hb : ∀ i < T, ‖g i‖ ≤ L) :
    ∃ b, IsLeast (newtonPenalty ρ '' V) b ∧ ∀ u ∈ V,
      BanditRL.OnlineLearning.comparatorRegret (fun i z => (f i z).toReal) x u T ≤
        newtonPenalty ρ u - b + 1 / (2 * μ) * slopeLogSum ρ μ g T ∧
      newtonPenalty ρ u - b + 1 / (2 * μ) * slopeLogSum ρ μ g T ≤
        newtonPenalty ρ u - b + (Fintype.card (Fin 1) : ℝ) / (2 * μ) *
          Real.log (1 + μ * T * L^2 / ((Fintype.card (Fin 1) : ℝ) * ρ)) :=
  @ons_dimension_regret (Fin 1) _ _ V hn hc hv ρ μ hρ hμ f x g T hf hL hx hg hd L hb

theorem verify_ons_dimension_regret_plane
    (V : Set (EuclideanSpace ℝ (Fin 2))) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (f : ℕ → EuclideanSpace ℝ (Fin 2) → EReal) (x g : ℕ → EuclideanSpace ℝ (Fin 2)) (T : ℕ)
    (hf : ∀ i < T, SourceProper (f i) ∧ ∀ z ∈ V, (SourceSubdifferential (f i) z).Nonempty)
    (hL : ∀ i < T, directionalGrowth V (f i) μ)
    (hx : onsDecisions V ρ μ x g T) (hg : ∀ i < T, g i ∈ SourceSubdifferential (f i) (x i))
    (hd : 0 < Fintype.card (Fin 2)) {L : ℝ} (hb : ∀ i < T, ‖g i‖ ≤ L) :
    ∃ b, IsLeast (newtonPenalty ρ '' V) b ∧ ∀ u ∈ V,
      BanditRL.OnlineLearning.comparatorRegret (fun i z => (f i z).toReal) x u T ≤
        newtonPenalty ρ u - b + 1 / (2 * μ) * slopeLogSum ρ μ g T ∧
      newtonPenalty ρ u - b + 1 / (2 * μ) * slopeLogSum ρ μ g T ≤
        newtonPenalty ρ u - b + (Fintype.card (Fin 2) : ℝ) / (2 * μ) *
          Real.log (1 + μ * T * L^2 / ((Fintype.card (Fin 2) : ℝ) * ρ)) :=
  @ons_dimension_regret (Fin 2) _ _ V hn hc hv ρ μ hρ hμ f x g T hf hL hx hg hd L hb

theorem verify_ons_bounded_run_line
    (V : Set (EuclideanSpace ℝ (Fin 1))) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (f : ℕ → EuclideanSpace ℝ (Fin 1) → EReal) (T : ℕ)
    (hf : ∀ i < T, SourceProper (f i) ∧ ∀ z ∈ V, (SourceSubdifferential (f i) z).Nonempty)
    (hL : ∀ i < T, directionalGrowth V (f i) μ)
    (hd : 0 < Fintype.card (Fin 1)) {L : ℝ}
    (hb : ∀ i < T, ∀ z ∈ V, ∀ v ∈ SourceSubdifferential (f i) z, ‖v‖ ≤ L) :
    ∃ x g b, onsDecisions V ρ μ x g T ∧ (∀ i < T, g i ∈ SourceSubdifferential (f i) (x i)) ∧
      IsLeast (newtonPenalty ρ '' V) b ∧ ∀ u ∈ V,
        BanditRL.OnlineLearning.comparatorRegret (fun i z => (f i z).toReal) x u T ≤
          newtonPenalty ρ u - b + (Fintype.card (Fin 1) : ℝ) / (2 * μ) *
            Real.log (1 + μ * T * L^2 / ((Fintype.card (Fin 1) : ℝ) * ρ)) :=
  @ons_bounded_run (Fin 1) _ _ V hn hc hv ρ μ hρ hμ f T hf hL hd L hb

theorem verify_ons_bounded_run_plane
    (V : Set (EuclideanSpace ℝ (Fin 2))) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (f : ℕ → EuclideanSpace ℝ (Fin 2) → EReal) (T : ℕ)
    (hf : ∀ i < T, SourceProper (f i) ∧ ∀ z ∈ V, (SourceSubdifferential (f i) z).Nonempty)
    (hL : ∀ i < T, directionalGrowth V (f i) μ)
    (hd : 0 < Fintype.card (Fin 2)) {L : ℝ}
    (hb : ∀ i < T, ∀ z ∈ V, ∀ v ∈ SourceSubdifferential (f i) z, ‖v‖ ≤ L) :
    ∃ x g b, onsDecisions V ρ μ x g T ∧ (∀ i < T, g i ∈ SourceSubdifferential (f i) (x i)) ∧
      IsLeast (newtonPenalty ρ '' V) b ∧ ∀ u ∈ V,
        BanditRL.OnlineLearning.comparatorRegret (fun i z => (f i z).toReal) x u T ≤
          newtonPenalty ρ u - b + (Fintype.card (Fin 2) : ℝ) / (2 * μ) *
            Real.log (1 + μ * T * L^2 / ((Fintype.card (Fin 2) : ℝ) * ρ)) :=
  @ons_bounded_run (Fin 2) _ _ V hn hc hv ρ μ hρ hμ f T hf hL hd L hb

end Tests.OnlineONSRegretCanary

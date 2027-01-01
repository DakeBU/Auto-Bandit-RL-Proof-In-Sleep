import BanditRLProof.OnlineKnownPenalty

namespace Tests.OnlineKnownPenaltyCanary

open Finset BanditRL.OnlineConvex BanditRL.OnlineRisk BanditRL.OnlineLearning.Leader

theorem immediate_conflict (Z : ℕ → Bool → ℝ)
    (hp : ∀ i < 0, Z i true = Z i false) (hd : Z 0 true ≠ Z 0 false) :
    ¬ ∃ R : (Fin 0 → ℝ) → ℝ, ∀ ω, R (observationPast Z 0 ω) = Z 0 ω :=
  past_conflict Z 0 true false hp hd

theorem later_conflict (Z : ℕ → Bool → ℝ)
    (hp : ∀ i < 3, Z i true = Z i false) (hd : Z 3 true ≠ Z 3 false) :
    ¬ ∃ R : (Fin 3 → ℝ) → ℝ, ∀ ω, R (observationPast Z 3 ω) = Z 3 ω :=
  past_conflict Z 3 true false hp hd

theorem unknown_first :
    let Z : ℕ → Bool → ℝ → ℝ := fun i b x =>
      if i = 0 then (if b then x else -x) else 0
    ¬ ∃ R : (Fin 0 → (ℝ → ℝ)) → (ℝ → ℝ), ∀ b, R (observationPast Z 0 b) = Z 0 b :=
  unknown_linear_loss 0

theorem unknown_eighth :
    let Z : ℕ → Bool → ℝ → ℝ := fun i b x =>
      if i = 7 then (if b then x else -x) else 0
    ¬ ∃ R : (Fin 7 → (ℝ → ℝ)) → (ℝ → ℝ), ∀ b, R (observationPast Z 7 b) = Z 7 b :=
  unknown_linear_loss 7

theorem first_charge (Z : ℕ → Bool → ℝ) (P : ℝ → ℝ) (R : (Fin 0 → ℝ) → ℝ → ℝ) :
    let Q := fun (h : Fin 0 → ℝ) (x : ℝ) => R h x + (((0:ℕ):ℝ)+1) * P x
    ∀ ω x, Q (observationPast Z 0 ω) x =
      R (observationPast Z 0 ω) x + (∑ _i ∈ range 0, P x) + P x :=
  known_penalty Z 0 P R

theorem six_charges (Z : ℕ → Bool → ℝ) (P : ℝ → ℝ) (R : (Fin 5 → ℝ) → ℝ → ℝ) :
    let Q := fun (h : Fin 5 → ℝ) (x : ℝ) => R h x + (((5:ℕ):ℝ)+1) * P x
    ∀ ω x, Q (observationPast Z 5 ω) x =
      R (observationPast Z 5 ω) x + (∑ _i ∈ range 5, P x) + P x :=
  known_penalty Z 5 P R

end Tests.OnlineKnownPenaltyCanary

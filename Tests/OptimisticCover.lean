import BanditRLProof.RL.OptimisticCover

open Set Metric Matrix BanditRLProof.OFUL
open scoped Matrix.Norms.Frobenius NNReal ENNReal
open BanditRLProof.RL.Covering

namespace Tests.OptimisticCoverCanary

theorem finite_actions {d : ℕ} {S A : Type*} [TopologicalSpace S] [DiscreteTopology S]
    [Finite A] [Nonempty A] (φ : S → A → EuclideanSpace ℝ (Fin d))
    (hφ : ∀ s a, ‖φ s a‖ ≤ 1) (ε : ℝ≥0) (he : 0 < ε) (he' : ε ≤ 1) :
    let N := coveringNumber ε (valueSet φ (fun _ _ => 0) 1 1 1 1)
    Real.log (N.toNat : ℝ) ≤
      d * Real.log (1 + 6 / (ε : ℝ)) + Real.log (1 + 6 / (ε : ℝ)) +
      ((d : ℝ) * (d + 1) / 2) * Real.log (1 + 18 * Real.sqrt d / (ε : ℝ)^2) := by
  have h := value_cover φ (fun _ _ => 0) 1 1 1 1 hφ one_pos one_pos one_pos le_rfl
    (fun w b V _ _ _ s => by
      obtain ⟨a,ha⟩ := Finite.exists_max (fun a => (0:ℝ) + optimisticScore w V b (φ s a))
      exact ⟨_,⟨a,rfl⟩,by rintro _ ⟨i,rfl⟩; exact ha i⟩) ε he he'
  simpa only [mul_one,one_mul,Real.sqrt_one,one_pow] using h.2.2

theorem empty_states (φ : Empty → Empty → EuclideanSpace ℝ (Fin 0)) (u : Empty → Empty → ℝ) :
    0 < coveringNumber 1 (valueSet φ u 1 1 1 1) ∧
      coveringNumber 1 (valueSet φ u 1 1 1 1) ≠ ⊤ := by
  have h := value_cover φ u 1 1 1 1 (fun s => nomatch s) one_pos one_pos one_pos le_rfl
    (fun _ _ _ _ _ _ s => nomatch s) 1 one_pos le_rfl
  exact ⟨h.1,h.2.1⟩

end Tests.OptimisticCoverCanary

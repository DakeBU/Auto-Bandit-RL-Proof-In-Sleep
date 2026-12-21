import BanditRLProof.OnlineOrthantWeights
open Finset
open Set
noncomputable section
open BanditRL.OnlineLearning.GroupNorm
namespace Tests.OnlineOrthantWeightsCanary

theorem negative_orthant {I : Type*} {q : (I → ℝ) → ℝ} (hq : normLaw q)
    (z : I → ℝ) (hz : ∀ i, z i ≤ 0) : squareOrthant q z = 0 := by
  have h : (fun i => Real.sqrt (z i)) = 0 := funext fun i =>
    Real.sqrt_eq_zero_of_nonpos (hz i)
  rw [squareOrthant,h,(hq.2.1 _).mpr rfl]
  norm_num

theorem zero_contact {I : Type*} [Fintype I] {q : (I → ℝ) → ℝ}
    (hq : normLaw q) (ha : absoluteSymmetry q) (ht : orthantTriangle q) :
    ∃ c : (I → ℝ) →ₗ[ℝ] ℝ, (∀ z, (∀ i, 0 ≤ z i) → 0 ≤ c z) ∧
      (∀ z : I → ℝ, c (fun i => (z i)^2) ≤ (q z)^2) ∧ c 0 = 0 := by
  obtain ⟨c,hc,hb,_⟩ := orthant_weights hq ha ht 0
  exact ⟨c,hc,hb,map_zero _⟩

theorem empty_columns {q : (Fin 0 → ℝ) → ℝ}
    (hq : normLaw q) (ha : absoluteSymmetry q) (ht : orthantTriangle q) (r : Fin 0 → ℝ) :
    ∃ c : (Fin 0 → ℝ) →ₗ[ℝ] ℝ, c (fun i => (r i)^2) = (q r)^2 := by
  obtain ⟨c,_,_,he⟩ := orthant_weights hq ha ht r
  exact ⟨c,he⟩

end Tests.OnlineOrthantWeightsCanary

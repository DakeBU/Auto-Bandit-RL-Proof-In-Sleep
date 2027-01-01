import BanditRLProof.OnlineGroupedDual
open Finset
noncomputable section
open BanditRL.OnlineLearning.GroupNorm
namespace Tests.OnlineGroupedDualCanary

theorem empty_group (p : ℝ → ℝ) (q : (Fin 0 → ℝ) → ℝ)
    (hp : normLaw p) (hq : normLaw q) (hs : absoluteSymmetry q) :
    supportValue (grouped p q) (fun _ => 0) = supportValue q (fun _ => 0) := by
  simpa using grouped_dual hp hq hs (fun _ => (0 : ℝ →ₗ[ℝ] ℝ))

theorem zero_price {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (p : E → ℝ) (hp : normLaw p) : supportValue p (fun _ => 0) = 0 := by
  obtain ⟨x,_,he⟩ := (support_attained hp (0 : E →ₗ[ℝ] ℝ)).1
  exact he.symm

theorem negative_weight (p : ℝ → ℝ) (hp : normLaw p) (f : ℝ →ₗ[ℝ] ℝ) :
    ∃ x, p x ≤ 3 ∧ f x = -3 * supportValue p f := by
  obtain ⟨u,hu,h⟩ := (support_attained hp f).1
  refine ⟨(-3:ℝ) • u,?_,?_⟩
  · rw [hp.2.2.1]
    norm_num
    linarith
  · rw [map_smul,h,smul_eq_mul]

end Tests.OnlineGroupedDualCanary

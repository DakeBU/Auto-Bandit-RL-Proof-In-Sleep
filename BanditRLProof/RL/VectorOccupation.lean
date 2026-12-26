import BanditRLProof.RL.PolicyFactor

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 112–114.
Expand a discounted vector series in singleton indicators on each path and integrate the finite table under the actual initial law.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace BanditRLProof.PolicyGradient

theorem path_vector_basis {X : Type*} [Fintype X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1) (v : X → E) (ω : ℕ → X) :
    HasSum (fun t : ℕ => γ^t • v (ω t))
      (∑ x, pathReturn (({x} : Set X).indicator 1) γ ω • v x) := by
  classical
  have hs (x : X) := (pathReturn_summable (eventPay_bounds {x}) hγ hlt ω).hasSum.smul_const (v x)
  have he := hasSum_sum (s := univ) fun x _ => hs x
  refine he.congr_fun ?_
  intro n
  simp [Set.indicator]

theorem vector_occupation {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1) (v : S × A → E) :
    let ν := paths (transition P π) (choose π ∘ₘ μ)
    (∫ ω, ∑' t : ℕ, γ^t • v (ω t) ∂ν) =
      (1-γ)⁻¹ • ∑ x, planMass P γ μ π x • v x := by
  intro ν
  have hi (x : S × A) := (pathReturn_integrable (measurable_one.indicator
    (measurableSet_singleton x)) (eventPay_bounds {x}) hγ hlt ν).smul_const (v x)
  simp_rw [fun ω => (path_vector_basis γ hγ hlt v ω).tsum_eq]
  rw [integral_finset_sum _ (fun x _ => hi x), Finset.smul_sum]
  apply sum_congr rfl
  intro x _
  rw [integral_smul_const, discounted_pair P π μ γ hγ hlt, smul_smul,
    inv_mul_cancel_left₀ (sub_pos.mpr hlt).ne']

end BanditRLProof.PolicyGradient

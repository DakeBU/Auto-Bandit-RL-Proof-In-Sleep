import BanditRLProof.RL.ConditionalTilt

/-!
Agarwal et al., June 27, 2026. Theorem A.5 on p. 190. Accumulate deterministic budgets at
one fixed parameter, using only the finite prefix of increments.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.Concentration
open scoped NNReal ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.ScalarConcentration

theorem prefix_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (n : ℕ) (X : ℕ → Ω → ℝ)
    (hx : ∀ i < n, Measurable[F (i+1)] (X i)) :
    Measurable[F n] (fun w => ∑ i ∈ Finset.range n, X i w) := by
  refine Finset.measurable_fun_sum _ fun i hi => ?_
  have h := Finset.mem_range.mp hi
  exact (hx i h).mono (F.mono h) le_rfl

theorem filtered_tilts :
  ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℕ mΩ) (n : ℕ) (X : ℕ → Ω → ℝ) (t : ℝ) (a : ℕ → ℝ),
    (∀ i < n, Measurable[F (i+1)] (X i)) →
    (∀ i < n, ∀ u : ℝ, Integrable (fun w => Real.exp (u * X i w)) P) →
    (∀ i < n, P[fun w => Real.exp (t * X i w) | F i] ≤ᵐ[P] (fun _ => Real.exp (a i))) →
    HasMGFUpperBoundAt (fun w => ∑ i ∈ Finset.range n, X i w)
      t (∑ i ∈ Finset.range n, a i) P := by
  intro Ω _ P _ F n X t a hx hi hc
  induction n with
  | zero =>
    constructor
    · intro u
      simp
    · simp [mgf]
  | succ n ih =>
    have hprev (i : ℕ) (hi : i < n) := hx i (Nat.lt_succ_of_lt hi)
    have hs := ih hprev (fun i h => hi i (Nat.lt_succ_of_lt h))
      (fun i h => hc i (Nat.lt_succ_of_lt h))
    simp only [Finset.sum_range_succ]
    exact conditional_tilt P (F n) (F.le n) _ (X n) t _ (a n)
      (prefix_measurable F n X hprev) hs (hi n n.lt_succ_self) (hc n n.lt_succ_self)

end BanditRLProof.RL.ScalarConcentration

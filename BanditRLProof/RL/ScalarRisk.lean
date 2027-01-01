import BanditRLProof.RL.ScalarExpectedCost

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 5, auxiliary analysis for Theorem 5.5, pp. 67–68.
Compare the prior average on square horizons after fixing one probe and the two endpoints.
-/

open MeasureTheory Filter Topology
noncomputable section
namespace BanditRLProof.RL.FixedPrior

theorem scalar_prior_test {Ω : Type*} [MeasurableSpace Ω] [Nonempty Ω]
    (D : Set ℝ) (hd : D.Nonempty) (hc : IsCompact D)
    (π : Measure ℝ) [IsProbabilityMeasure π]
    (valid : ∀ᵐ m ∂π, ∀ z ∈ D, |m*z| ≤ 1) :
    ∃ a ∈ D, ∃ l ∈ D, ∃ h ∈ D, (∀ y ∈ D, |y| ≤ |a| ∧ l ≤ y ∧ y ≤ h) ∧
      ∀ R : ℕ → ℝ → ℝ, (∀ k, Integrable (R k) π) →
      (∀ k : ℕ, 16 ≤ k → ∀ᵐ m ∂π,
        ∃ y ∈ D, (∀ z ∈ D, m*z ≤ m*y) ∧ ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧
          ∃ r : ℕ → Ω → ℝ, (∀ i, Measurable (r i)) ∧
          (∀ i < k^2, ∀ᵐ ω ∂μ, |r i ω| ≤ 1) ∧
          (∀ i < k^2, observedMean μ m a l h ((k:ℝ)/10000)
            (beforeSum ((k:ℝ)/10000) r i) (r i)) ∧
          R k m = ∑ i ∈ Finset.range (k^2), ∫ ω,
            comparatorCost m a l h ((k:ℝ)/10000) y r i ω ∂μ) →
      ∀ᶠ k : ℕ in atTop, 16 ≤ k ∧ (∫ m, R k m ∂π) < Real.sqrt ((k:ℝ)^2)/2500 := by
  obtain ⟨a,ha,l,hl,h,hh,H⟩ := compact_actions D hd hc
  refine ⟨a,ha,l,hl,h,hh,H,?_⟩
  intro R hI law
  apply below_square_target π (fun m => |m*a|) (by fun_prop) (fun _ => abs_nonneg _) R hI
  intro k hk
  filter_upwards [law k hk,valid] with m hm hv
  obtain ⟨y,hy,_,μ,hμ,r,hr,hz,ht,he⟩ := hm
  letI : IsProbabilityMeasure μ := hμ
  have hb : 0 < (k:ℝ)/10000 := by
    have : 0 < k := by omega
    positivity
  obtain ⟨hya,hyl,hyh⟩ := H y hy
  rw [he]
  exact square_conversion k |m*a| _ (scalar_expected_cost μ m a l h y _ (k^2) hyl hyh
    hya (H l hl).1 (H h hh).1 hb (hv a ha) r hr hz ht)

end BanditRLProof.RL.FixedPrior

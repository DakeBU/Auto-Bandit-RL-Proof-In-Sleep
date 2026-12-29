import BanditRLProof.RL.ScalarRiskIntegral

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 5, auxiliary analysis for Theorem 5.5, pp. 67–68.
Represent each conditional risk by a measurable trajectory kernel and compare its average under one fixed prior.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ProbabilityTheory
noncomputable section
namespace BanditRLProof.RL.FixedPrior

theorem kernel_square_comparison {Ω : Type*} [mΩ : MeasurableSpace Ω] [Nonempty Ω]
    (D : Set ℝ) (hd : D.Nonempty) (hc : IsCompact D)
    (π : Measure ℝ) [IsProbabilityMeasure π]
    (valid : ∀ᵐ m ∂π, ∀ z ∈ D, |m*z| ≤ 1) :
    ∃ a ∈ D, ∃ l ∈ D, ∃ h ∈ D, (∀ y ∈ D, |y| ≤ |a| ∧ l ≤ y ∧ y ≤ h) ∧
      ∀ K : ℕ → Kernel ℝ Ω, (∀ k, IsMarkovKernel (K k)) →
      ∀ r : ℕ → ℕ → Ω → ℝ, (∀ k i, Measurable (r k i)) →
      (∀ k : ℕ, 16 ≤ k → ∀ᵐ m ∂π, ∀ i < k^2,
        (∀ᵐ ω ∂(K k m), |r k i ω| ≤ 1) ∧
        ∃ G : MeasurableSpace Ω, G ≤ mΩ ∧ (∀ t < i, Measurable[G] (r k t)) ∧
          ((K k m)[r k i | G] =ᵐ[K k m] fun ω =>
            m*scalarAction a l h ((k:ℝ)/10000) (beforeSum ((k:ℝ)/10000) (r k) i ω))) →
      ∀ᶠ k : ℕ in atTop, 16 ≤ k ∧
        (∫ m, scalarRisk (K k) a l h ((k:ℝ)/10000) (r k) (k^2) m ∂π) <
          Real.sqrt ((k:ℝ)^2)/2500 := by
  obtain ⟨a,ha,l,hl,h,hh,H,main⟩ := scalar_prior_test (Ω := Ω) D hd hc π valid
  refine ⟨a,ha,l,hl,h,hh,H,?_⟩
  intro K hk r hr law
  letI : ∀ k, IsMarkovKernel (K k) := hk
  apply main (fun k => scalarRisk (K k) a l h ((k:ℝ)/10000) (r k) (k^2))
  · exact fun k => scalar_risk_integrable (K k) D _ _ _ _ ha hl hh π valid _ (hr k) _
  intro k hk'
  filter_upwards [law k hk'] with m hm
  obtain ⟨hy,ho⟩ := best_end_optimal D l h m hl hh (fun z hz => (H z hz).2)
  refine ⟨bestEnd l h m,hy,ho,K k m,inferInstance,r k,hr k,
    fun i hi => (hm i hi).1,?_,path_integral (K k m) m a l h _ _ _ (hr k) _⟩
  intro i hi
  obtain ⟨G,hG,hp,he⟩ := (hm i hi).2
  refine history_test (mΩ := mΩ) (K k m) hG m a l h _ (r k) i hp ?_ he
  exact (integrable_const (1:ℝ)).mono' (hr k i).aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using (hm i hi).1)

end BanditRLProof.RL.FixedPrior

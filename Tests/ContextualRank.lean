import BanditRLProof.RL.ContextualRank

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.ContextualRankCanary

theorem full_ball {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ] (d : ℕ)
    (φ : S × A → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (π : {v : EuclideanSpace ℝ (Fin d) // ‖v‖ ≤ R} → ℕ → S → A)
    (hm : Measurable φ) (hb : ∀ x, ‖φ x‖ ≤ 1) (hr : ∀ x, M.r 0 x = ⟪u,φ x⟫)
    (hc : ∀ g, consistent 1 (fun _ => table (fun y => (φ y).ofLp) g.val.ofLp) (π g)) :
    qRank M μ 1 d (fun g _ => table (fun y => (φ y).ofLp) g.val.ofLp) π :=
  (contextual_rank M μ d φ u Subtype.val π R hm hb hr (fun g => g.property) hc).1

theorem mean_reward {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] (M : Model S A) (μ : Measure S) (q : ℕ → S × A → ℝ)
    (π : ℕ → S → A) (hc : consistent 1 q π) :
    qError M μ 1 0 π q = ∫ s, q 0 (s,π 0 s) - M.r 0 (s,π 0 s) ∂μ := by
  let K : Kernel (S × A) ℝ := Kernel.deterministic (M.r 0) (M.meas 0)
  haveI : IsMarkovKernel K := by unfold K; infer_instance
  have hi (x) : Integrable (fun r => r) (K x) := by
    simp [K,Kernel.deterministic_apply,integrable_dirac]
  have hm (x) : (∫ r, r ∂K x) = M.r 0 x := by simp [K]
  simpa [K] using reward_kernel M μ q π π hc.1 hc K hi hm

end Tests.ContextualRankCanary

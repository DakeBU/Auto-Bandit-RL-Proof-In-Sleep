import BanditRLProof.RL.ScalarPast
import Mathlib.Tactic

open MeasureTheory Filter Topology
open scoped ProbabilityTheory
noncomputable section
namespace Tests.ScalarPastCanary

open BanditRLProof.RL.FixedPrior

theorem empty_prefix (G : MeasurableSpace ℕ) (r : ℕ → ℕ → ℝ) :
    Measurable[G] (beforeSum 1 r 0) :=
  balance_past G 1 r 0 (by simp)

theorem initial_decision (G : MeasurableSpace ℕ) (r : ℕ → ℕ → ℝ) :
    Measurable[G] (fun ω => scalarAction 1 (-1) 1 1 (beforeSum 1 r 0 ω)) :=
  action_past G 1 (-1) 1 1 r 0 (by simp)

theorem history_includes_only_first (G : MeasurableSpace ℕ)
    (r : ℕ → ℕ → ℝ) (hp : Measurable[G] (r 0)) :
    Measurable[G] (beforeSum 3 r 1) := by
  refine balance_past G 3 r 1 ?_
  intro t ht
  have : t = 0 := by omega
  subst t
  exact hp

theorem signed_indicator {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : MeasurableSpace Ω) (hG : G ≤ mΩ)
    (S Z Y : Ω → ℝ) (hs : Measurable[G] S) (hz : Integrable Z μ)
    (hc : μ[Z | G] =ᵐ[μ] Y) :
    (∫ ω, (if S ω < 0 then (-1:ℝ) else 1)*(Z ω-Y ω) ∂μ) = 0 := by
  have hw : Measurable[G] (fun ω => if S ω < 0 then (-1:ℝ) else 1) :=
    Measurable.ite (measurableSet_lt hs measurable_const) measurable_const measurable_const
  exact (residual_multiplier (mΩ := mΩ) μ hG Z Y _ hz hw
    ⟨1,fun ω => by split_ifs <;> norm_num⟩ hc).2

end Tests.ScalarPastCanary

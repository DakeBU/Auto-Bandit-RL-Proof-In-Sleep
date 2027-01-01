import BanditRLProof.OnlineSeedPolicy
import Mathlib.Tactic

open Finset MeasureTheory BanditRL.OnlineLinearization BanditRL.OnlineCombine
noncomputable section
namespace Tests.OnlineSeedPolicyCanary

open BanditRL.OnlineLower

def interval : Domain (E := ℝ) :=
  ⟨Set.Icc 2 5,⟨2,by norm_num⟩,isClosed_Icc,convex_Icc _ _⟩

def seeded (b : Bool) : LinearPolicy (E := ℝ) := fun _ _ => if b then 2 else 5

theorem diameter : Metric.diam interval.carrier = 3 := by
  change Metric.diam (Set.Icc (2:ℝ) 5) = 3
  rw [Real.diam_Icc (by norm_num)]
  norm_num

theorem left_seed (g : ℕ → ℝ) (t : ℕ) : linearRun (seeded true) g t = 2 := rfl

theorem right_seed (g : ℕ → ℝ) (t : ℕ) : linearRun (seeded false) g t = 5 := rfl

theorem measurable_seed (μ : Measure Bool) (t : ℕ) (u : Fin t → ℝ) :
    AEStronglyMeasurable (fun b => seeded b t u) μ :=
  (measurable_of_countable _).aestronglyMeasurable

theorem both_legal (μ : Measure Bool) (t : ℕ) (u : Fin t → ℝ) :
    ∀ᵐ b ∂μ, seeded b t u ∈ interval.carrier := by
  apply Filter.Eventually.of_forall
  intro b
  cases b <;> norm_num [seeded,interval]

theorem bounded_integral (μ : Measure Bool) [IsProbabilityMeasure μ] (t : ℕ)
    (u : Fin t → ℝ) : Integrable (fun b => seeded b t u) μ :=
  policy_seed_integrable μ interval isCompact_Icc.isBounded seeded
    (measurable_seed μ) (both_legal μ) t u

end Tests.OnlineSeedPolicyCanary

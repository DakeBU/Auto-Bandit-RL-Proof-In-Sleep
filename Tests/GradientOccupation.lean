import BanditRLProof.RL.GradientOccupation
import Tests.GradientScore
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace Tests.GradientOccupationCanary

open BanditRLProof.PolicyGradient Tests.GradientScoreCanary

def sourceUnit : Kernel (Unit × Bool) Unit := Kernel.const _ (Measure.dirac ())

instance source_unit_markov : IsMarkovKernel sourceUnit := by unfold sourceUnit; infer_instance

def firstPrize (x : Unit × Bool) : ℝ := if x.2 then 1 else 0

theorem valid_prize (x : Unit × Bool) : firstPrize x ∈ Set.Icc 0 1 := by
  unfold firstPrize
  split <;> simp

theorem actor_stationary {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] (v : Θ)
    (γ : ℝ) (hg : 0 ≤ γ) (hl : γ < 1) (x : Unit × Bool) :
    planMass sourceUnit γ (Measure.dirac ()) (actor v 0) x = 1/2 := by
  have hs := (average_flow sourceUnit (actor v 0) hg hl (Measure.dirac ())).2.1
  rw [Fintype.sum_prod_type] at hs
  have h : visits (planMass sourceUnit γ (Measure.dirac ()) (actor v 0)) () = 1 := by
    simpa [visits] using hs
  rcases x with ⟨⟨⟩,a⟩
  rw [discounted_factor sourceUnit (actor v 0) _ γ hg hl, h, one_mul]
  exact balanced_actor v ((),a)

theorem actor_gap {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] (v : Θ)
    (γ : ℝ) (hg : 0 ≤ γ) (hl : γ < 1) :
    actionValue sourceUnit (actor v 0) firstPrize γ ((),true) -
      actionValue sourceUnit (actor v 0) firstPrize γ ((),false) = 1 := by
  rw [(stationary_consistency sourceUnit (actor v 0) valid_prize hg hl).2,
    (stationary_consistency sourceUnit (actor v 0) valid_prize hg hl).2]
  simp [firstPrize, sourceUnit]

def actorTotal {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] (v : Θ) (γ : ℝ) (u : Θ) : ℝ :=
  expected (transition sourceUnit (actor v u)) (choose (actor v u) ∘ₘ Measure.dirac ())
    firstPrize γ

theorem response_vector {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] (v : Θ)
    (γ : ℝ) (hg : 0 ≤ γ) (hl : γ < 1) :
    HasGradientAt (actorTotal v γ) ((1-γ)⁻¹ • ((1:ℝ)/2) • v) 0 := by
  have h := theorem_9_4_occupation sourceUnit (Measure.dirac ()) γ hg hl firstPrize valid_prize
    (actor v) 0 (smooth_actor v 0)
  unfold actorTotal
  convert h using 1
  simp only [actor_stationary v γ hg hl, opposite_vectors, Fintype.sum_prod_type]
  simp [BanditRL.OnlineBetting.signedOutcome]
  rw [sub_eq_iff_eq_add.mp (actor_gap v γ hg hl)]
  module

end Tests.GradientOccupationCanary

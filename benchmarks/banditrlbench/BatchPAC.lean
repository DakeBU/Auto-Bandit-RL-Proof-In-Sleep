import BanditRLProof.RL.FiniteHorizonIIDAllCoordinateFiniteBatchConfidence
import BanditRLProof.RL.FiniteHorizonAdaptiveEmpiricalOptimisticOccupancyEnvelope

/- Internal worked consequence of the library's iid batch certificate.
   This controls one policy's expected loss outside an exceptional set of
   batches, with no online mistake-count claim. -/
open MeasureTheory
open scoped ENNReal ProbabilityTheory
universe u v

namespace BanditRLProof
namespace FiniteHorizonRL

variable {State : Type u} {Action : Type v}
    [MeasurableSpace State] [MeasurableSpace Action]
    [Fintype State] [Fintype Action]
    [DecidableEq State] [DecidableEq Action]
    [MeasurableSingletonClass State] [MeasurableSingletonClass Action]
    [Nonempty Action]

namespace MarkovPolicy
theorem batchPolicyPAC
    {mdp : MDP State Action} (policy : MarkovPolicy mdp)
    (initialState : Measure State) [IsProbabilityMeasure initialState]
    (episodes : Nat) (hepisodes : 0 < episodes)
    (delta : Real) (hdelta : 0 < delta) (hdelta_le_one : delta ≤ 1)
    (defaultState : State) (rewardBound transitionBudget : Real)
    (hrewardBound : ∀ state action, |mdp.reward state action| ≤ rewardBound)
    (htransitionBudget_nonneg : 0 ≤ transitionBudget)
    (hmargin : ∀ coordinate : VisitCoordinate mdp,
      simultaneousCountConfidenceRadius mdp episodes delta <
        coordinate.expectedCount policy initialState episodes)
    (hcover : ∀ (remaining : Nat)
        (hremaining : remaining + 1 ≤ mdp.horizon)
        (state : State) (action : Action),
      (∑ nextState,
          policy.expectedCountTransitionCoordinateRadius
              initialState episodes delta
              (mdp.decisionStageRemaining remaining hremaining)
              state action nextState *
            empiricalFiniteBatchValueEnvelope
              rewardBound transitionBudget remaining) ≤
        transitionBudget)
    (ε : ℝ)
    (size : (mdp.horizon : ℝ) * (2 * transitionBudget) ≤ ε) :
    MeasurableSet
        (policy.simultaneousCountBadEvent initialState episodes delta) ∧
      (policy.iidEpisodeBatchMeasure initialState episodes)
          (policy.simultaneousCountBadEvent initialState episodes delta) ≤
        ENNReal.ofReal delta ∧
      ∀ᵐ batch ∂policy.iidEpisodeBatchMeasure initialState episodes,
        batch ∉ policy.simultaneousCountBadEvent initialState episodes delta →
          let model := mdp.allCoordinateEmpiricalFiniteBatchModel
            episodes batch defaultState transitionBudget
          model.plan.optimisticPolicy.expectedRegret initialState ≤ ε := by
  obtain ⟨hmeas, htail, hpolicy⟩ :=
    policy.iidEpisodeBatch_allCoordinate_optimism_and_expectedRegret
      initialState episodes hepisodes delta hdelta hdelta_le_one defaultState
      rewardBound transitionBudget hrewardBound htransitionBudget_nonneg hmargin hcover
  refine ⟨hmeas, htail, ?_⟩
  filter_upwards [hpolicy] with batch hbatch
  intro outside
  let model := mdp.allCoordinateEmpiricalFiniteBatchModel
    episodes batch defaultState transitionBudget
  have bound := (hbatch outside).2
  have constant : (fun remaining hremaining state =>
      2 * model.plan.selectedRadiusRemaining remaining hremaining state) =
      (fun _ _ _ => 2 * transitionBudget) := by
    funext remaining hremaining state
    simp [model, MDP.allCoordinateEmpiricalFiniteBatchModel, MDP.FiniteBatchModel.plan,
      MDP.EstimatedModelPlan.selectedRadiusRemaining]
  rw [constant, MarkovPolicy.occupancySumRemaining_const] at bound
  exact bound.trans size

#print axioms batchPolicyPAC
end MarkovPolicy
end FiniteHorizonRL
end BanditRLProof

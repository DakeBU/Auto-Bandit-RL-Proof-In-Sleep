import BanditRLProof.OnlineEnsembleComparison
import Tests.OnlineProjectedAdvice
import Tests.OnlineEnsembleRun

namespace Tests.OnlineEnsembleComparisonCanary

open Finset BanditRL.OnlineConvex BanditRL.OnlineGradientDescent BanditRL.OnlineGamma BanditRL.OnlineEntropy BanditRL.OnlineEnsemble
open scoped NNReal
open Tests.OnlineProjectedAdviceCanary
open Tests.OnlineEnsembleRunCanary

local notation "UnitPrice" => (fun _ : Fin 1 => (1:ℝ))
local notation "UnitFunction" => (fun (_ : ℕ) (x : ℝ) => (x : EReal))

theorem unit_lip : ∀ t < 1, SourceLipschitzOn (UnitFunction t) Set.univ 1 := by
  intro t _
  refine ⟨fun x _ => ⟨x,rfl⟩,?_⟩
  intro x _ y _
  simp [Real.norm_eq_abs]

theorem unit_actions_start {V : Domain ℝ} {p y : ℕ → Fin 1 → ℝ} {g : ℕ → ℝ}
    (run : ensembleRun (fun _ => V) UnitPrice UnitPrice 0 (1/6) UnitFunction p y g 1) :
    y 0 = 0 :=
  funext fun i => (run.1 i).1

theorem unit_fee_bound {V : Domain ℝ} (hv : V.carrier = Metric.closedBall 0 1)
    {p y : ℕ → Fin 1 → ℝ} {g : ℕ → ℝ}
    (run : ensembleRun (fun _ => V) UnitPrice UnitPrice 0 (1/6) UnitFunction p y g 1) :
    |ensembleCharge (g 0) (y 0) 0| ≤ 1 :=
  ensemble_fees run linear_unit_positive (fun _ => hv) (L := 1) (fun _ => by norm_num)
    unit_lip 0 zero_lt_one 0

theorem unit_play {V : Domain ℝ} (hv : V.carrier = Metric.closedBall 0 1)
    {p y : ℕ → Fin 1 → ℝ} {g : ℕ → ℝ}
    (run : ensembleRun (fun _ => V) UnitPrice UnitPrice 0 (1/6) UnitFunction p y g 1) :
    scalePlay (1/6) UnitPrice (fun t => ensembleCharge (g t) (y t)) p 1 :=
  ensemble_admissible run linear_unit_positive (fun _ => hv) (L := 1) (by norm_num)
    (fun _ => by norm_num) unit_lip linear_unit_min (by norm_num)

theorem unit_expert_cost {V : Domain ℝ} (hv : V.carrier = Metric.closedBall 0 1)
    {p y : ℕ → Fin 1 → ℝ} {g : ℕ → ℝ}
    (run : ensembleRun (fun _ => V) UnitPrice UnitPrice 0 (1/6) UnitFunction p y g 1) :
    (∑ t ∈ range 1, inner ℝ (g t) (y t 0 - (-1))) ≤ (1:ℝ) := by
  have h := ensemble_expert_bound run linear_unit_positive (fun _ => hv) (L := 1)
    (by norm_num) (fun _ => by norm_num) unit_lip zero_lt_one (fun _ => by norm_num)
    (-1) 0 (by norm_num)
  simpa using h

theorem unit_loss_transfer {V : Domain ℝ} (hv : V.carrier = Metric.closedBall 0 1)
    {p y : ℕ → Fin 1 → ℝ} {g : ℕ → ℝ}
    (run : ensembleRun (fun _ => V) UnitPrice UnitPrice 0 (1/6) UnitFunction p y g 1) :
    (∑ t ∈ range 1, ((UnitFunction t (ensembleMix (p t) (y t))).toReal -
      (UnitFunction t (-1)).toReal)) ≤
      (∑ t ∈ range 1, ((∑ i, ensembleCharge (g t) (y t) i * p t i) - ensembleCharge (g t) (y t) 0)) + 1 := by
  have h := ensemble_comparison run linear_unit_positive (fun _ => hv) (L := 1)
    (by norm_num) (fun _ => by norm_num) unit_lip zero_lt_one (fun _ => by norm_num)
    (-1) 0 (by norm_num)
  simpa using h

theorem unit_attainment :
    ∃ (V : Domain ℝ) (p y : ℕ → Fin 1 → ℝ) (g : ℕ → ℝ),
      V.carrier = Metric.closedBall 0 1 ∧
      ensembleRun (fun _ => V) UnitPrice UnitPrice 0 (1/6) UnitFunction p y g 1 ∧
      (∑ t ∈ range 1, ((UnitFunction t (ensembleMix (p t) (y t))).toReal -
      (UnitFunction t (-1)).toReal)) = 1 ∧
      (∑ t ∈ range 1, ((∑ i, ensembleCharge (g t) (y t) i * p t i) - ensembleCharge (g t) (y t) 0)) = 0 := by
  obtain ⟨V,hv⟩ := advice_unit_domain
  obtain ⟨p,y,g,run,_⟩ := linear_unit_run V
  refine ⟨V,p,y,g,hv,run,?_⟩
  simp [unit_actions_start run,ensembleMix,ensembleCharge]

end Tests.OnlineEnsembleComparisonCanary

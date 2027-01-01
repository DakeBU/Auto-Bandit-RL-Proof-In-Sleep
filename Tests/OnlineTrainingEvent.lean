import BanditRLProof.OnlineTrainingEvent
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineLearning BanditRL.OnlineTraining BanditRL.OnlineSampling

noncomputable section
namespace Tests.OnlineTrainingEventCanary

open BanditRL.OnlineRisk

abbrev PairDraw := Fin 2 → Bool

def bitLoss (x z : Bool) : ℝ := if x = z then 0 else 1

def bitObs (i : ℕ) (ω : PairDraw) := if h : i < 2 then ω ⟨i,h⟩ else ω 0

def pastBit (i : ℕ) (ω : PairDraw) := if i = 0 then true else ω 0

def penalty (x : Bool) (_ : ℕ) : ℝ := if x then 1 else 2

def bitsLaw := Measure.pi (fun _ : Fin 2 => Measure.dirac true)

instance : IsProbabilityMeasure bitsLaw := by unfold bitsLaw; infer_instance

theorem bit_joint : Measurable (Function.uncurry bitLoss) := measurable_of_countable _

theorem bit_bounds (v z) : bitLoss v z ∈ Set.Icc (0:ℝ) 1 := by
  unfold bitLoss
  split <;> simp

theorem obs_at (i) (hi : i < 2) : bitObs i = fun ω => ω ⟨i,hi⟩ := by
  funext ω
  simp [bitObs,hi]

theorem obs_meas (i) (hi : i < 2) : Measurable (bitObs i) := by
  rw [obs_at i hi]
  exact measurable_pi_apply _

theorem obs_indep : iIndepFun (fun i : Fin 2 => bitObs i.val) bitsLaw := by
  rw [show (fun i : Fin 2 => bitObs i.val) = fun i ω => ω i from
    funext fun i => obs_at i.val i.isLt]
  exact iIndepFun_pi (μ := fun _ : Fin 2 => Measure.dirac true)
    (X := fun _ => id) (fun _ => aemeasurable_id)

theorem obs_law (i) (hi : i < 2) : bitsLaw.map (bitObs i) = Measure.dirac true := by
  rw [obs_at i hi]
  exact (measurePreserving_eval (fun _ : Fin 2 => Measure.dirac true) ⟨i,hi⟩).map_eq

theorem past_rule (i : ℕ) (_ : i < 2) :
    ∃ a : (Fin i → Bool) → Bool, Measurable a ∧ ∀ ω, pastBit i ω = a (observationPast bitObs i ω) := by
  cases i with
  | zero => exact ⟨fun _ => true,measurable_const,fun _ => rfl⟩
  | succ i => exact ⟨fun z => z 0,measurable_pi_apply _,fun _ => rfl⟩

theorem past_meas (i : Fin 2) : Measurable (pastBit i.val) :=
  training_outputs_measurable bitObs obs_meas pastBit past_rule i

theorem empty_average (ρ : Measure Bool) [IsProbabilityMeasure ρ] :
    Measurable (fun ω => (∑ t ∈ range 0, population ρ bitLoss (pastBit t ω)) / (0 : ℕ)) :=
  training_average_measurable ρ bitLoss bit_joint pastBit (fun i : Fin 0 => i.elim0)

theorem bit_regret (ω : PairDraw) (u : Bool) :
    comparatorRegret (fun t v => bitLoss v (bitObs t ω)) (fun t => pastBit t ω) u 2 ≤ penalty u 2 := by
  cases u <;> cases ha : ω 0 <;> cases hb : ω 1 <;>
    norm_num [comparatorRegret, sum_range_succ, bitLoss, pastBit, bitObs, penalty, ha, hb]

theorem penalty_min :
    ∃ v : Bool, ∀ u, population (Measure.dirac true) bitLoss v + penalty v 2 / (2:ℕ) ≤
      population (Measure.dirac true) bitLoss u + penalty u 2 / (2:ℕ) := by
  refine ⟨true,fun u => ?_⟩
  cases u <;> norm_num [population,bitLoss,penalty]

theorem average_certificate (δ : ℝ) (hd : 0 < δ) (hl : δ < 1) :
    ∃ v : Bool, 1 - δ ≤ bitsLaw.real
      {ω | (∑ t ∈ range 2, population (Measure.dirac true) bitLoss (pastBit t ω)) / (2 : ℕ) ≤
      population (Measure.dirac true) bitLoss v + penalty v 2 / (2:ℕ) +
        2 * Real.sqrt (2 * Real.log (2/δ) / (2:ℕ))} := by
  obtain ⟨v,_,_,hp⟩ := training_average_event bitsLaw (Measure.dirac true) bitLoss bit_joint
    bit_bounds 2 bitObs obs_meas obs_indep obs_law pastBit past_rule penalty bit_regret δ hd hl penalty_min
  exact ⟨v,hp⟩

end Tests.OnlineTrainingEventCanary

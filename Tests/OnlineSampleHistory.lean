import BanditRLProof.OnlineSampleHistory
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineToBatch
open scoped ENNReal

noncomputable section

namespace Tests.OnlineSampleHistoryCanary

theorem fixed_seed {Ω D E : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → D) (Z : Ω → E)
    (hy : Measurable Y) (hz : Measurable Z) (hind : IndepFun Y Z P) :
    IndepFun (fun ω => ((), Y ω)) Z P :=
  independent_seed_pair measurable_const hy hz (indepFun_const_left () _) hind

theorem arbitrary_seed {Ω R : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
    (P : Measure Ω) [IsProbabilityMeasure P] (U : Ω → R) (hu : Measurable U) :
    IndepFun (fun ω => (U ω, (3 : ℕ))) (fun _ => (4 : ℕ)) P :=
  independent_seed_pair hu measurable_const measurable_const
    (indepFun_const_right U (3, 4)) (indepFun_const_left _ _)

theorem first_prediction {Ω R D : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
    [MeasurableSpace D] (P : Measure Ω) [IsProbabilityMeasure P] (U : Ω → R)
    (Z : Ω → D) (hu : Measurable U) (hz : Measurable Z) (hind : IndepFun U Z P) :
    IndepFun (fun ω => U ω) Z P := by
  have hs : IndepFun U (fun ω (_ : Fin 1) => Z ω) P :=
    hind.comp measurable_id (measurable_pi_lambda _ fun _ => measurable_id)
  exact (past_prediction_independent (T := 1) U (fun _ => Z) (fun _ => U)
    hu (fun _ _ => hz) iIndepFun.of_subsingleton hs
    (fun _ _ => ⟨Prod.fst, measurable_fst, fun _ => rfl⟩) (t := 0) (by decide)).2

theorem past_sample {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : ℕ → Ω → ℝ) (hz : ∀ i < 2, Measurable (Z i))
    (hind : iIndepFun (fun i : Fin 2 => Z i.val) P) :
    IndepFun (Z 0) (Z 1) P := by
  let X : ℕ → Ω → ℝ := fun t ω => if t = 0 then 0 else Z 0 ω
  have hp : ∀ t < 2, ∃ A : Unit × (Fin t → ℝ) → ℝ, Measurable A ∧
      ∀ ω, X t ω = A ((), fun j => Z j.val ω) := by
    intro t ht
    interval_cases t
    · exact ⟨fun _ => 0, measurable_const, fun _ => rfl⟩
    · exact ⟨fun p => p.2 0, (measurable_pi_apply _).comp measurable_snd, fun _ => rfl⟩
  exact (past_prediction_independent (T := 2) (fun _ => ()) Z X measurable_const hz
    hind (indepFun_const_left () _) hp (t := 1) (by decide)).2

end Tests.OnlineSampleHistoryCanary

import BanditRLProof.RL.OfflinePlanning
open MeasureTheory ProbabilityTheory BanditRLProof.FixedRegression
namespace Tests.OfflineCanary
noncomputable section

def coin : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure
instance coin_prob : IsProbabilityMeasure coin := by unfold coin; infer_instance

def row (n : ℕ) := rowLaw (fun _ : Unit => coin) (fun _ : Fin n => ())
def draw {n : ℕ} (_h : ℕ) (ω : Fin n → Bool) := ω

theorem independent_inside (n h : ℕ) :
    iIndepFun (fun i (ω : Fin n → Bool) => draw h ω i) (row n) := by
  exact iIndepFun_pi (μ := fun _ : Fin n => coin) (X := fun _ => id)
    (fun _ => aemeasurable_id)

theorem first_half (n : ℕ) (i : Fin n) :
    (row n).real {ω | ω i = true} = 1/2 := by
  have hp := measurePreserving_eval (fun _ : Fin n => coin) i
  change (row n).real (Function.eval i ⁻¹' {true}) = _
  unfold row rowLaw Measure.real
  rw [← Measure.map_apply hp.measurable (measurableSet_singleton true),hp.map_eq,coin,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),PMF.uniformOfFintype_apply]
  norm_num

theorem dependent_dates (n : ℕ) [NeZero n] :
    ¬ IndepFun (draw 0) (draw 1) (row n) := by
  intro hi
  let B := {ω : Fin n → Bool | ω 0 = true}
  have hev : Measurable (fun ω : Fin n → Bool => ω 0) := measurable_pi_apply 0
  have hm : MeasurableSet B := hev (measurableSet_singleton true)
  have he := hi.measure_inter_preimage_eq_mul B B hm hm
  change row n (B ∩ B) = row n B * row n B at he
  rw [Set.inter_self] at he
  have h := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_mul] at h
  change (row n).real B = (row n).real B * (row n).real B at h
  unfold B at h
  rw [first_half] at h
  norm_num at h

end
end Tests.OfflineCanary

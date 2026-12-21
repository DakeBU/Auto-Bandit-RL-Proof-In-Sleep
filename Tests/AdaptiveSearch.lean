import BanditRLProof.LowerBounds.AdaptiveSearch
open MeasureTheory ProbabilityTheory
noncomputable section
open BanditRLProof.LowerBounds
namespace Tests.AdaptiveSearchCanary

theorem zero_budget {A Q Y X : Type*} [MeasurableSpace A] [MeasurableSpace Q]
    [MeasurableSpace Y] [MeasurableSpace X] [DecidableEq A] [Fintype A]
    (D : SearchRule A Q Y X) (S : A → Q → Y) (r : A → Q → ℝ) (x : X) :
    (∑ k, recovery D S r k 0 x) = 1 := by
  simp [recovery]

theorem no_signal {A Q Y X : Type*} [MeasurableSpace A] [MeasurableSpace Q]
    [MeasurableSpace Y] [MeasurableSpace X] [DecidableEq A] [MeasurableSingletonClass A]
    [Finite Q] [MeasurableSingletonClass Q] [Fintype A]
    (D : SearchRule A Q Y X) (s : Q → Y) (r : Q → ℝ)
    (n : ℕ) (ν : Measure X) [IsProbabilityMeasure ν] :
    (∑ k, ∫ x, recovery D (fun _ => s) (fun _ => r) k n x ∂ν) ≤ 1 := by
  simpa using seeded_sum D (fun _ => s) (fun _ => r) s r (fun _ => ∅)
    0 0 le_rfl (by simp) (by simp) n ν

def readBit : SearchRule (Fin 2) (Fin 1) (Fin 2) (Fin 2) where
  ask _ _ := 0
  move _ _ y _ := y
  guess := id
  ask_meas _ := measurable_const
  move_meas _ := measurable_fst.comp measurable_snd
  guess_meas := measurable_id

theorem visible (k x : Fin 2) :
    recovery readBit (fun a _ => a) (fun _ _ => 0) k 1 x = 1 := by
  simp [recovery,readBit]

theorem visible_total (x : Fin 2) :
    (∑ k, recovery readBit (fun a _ => a) (fun _ _ => 0) k 1 x) = 2 := by
  simp [visible]

end Tests.AdaptiveSearchCanary

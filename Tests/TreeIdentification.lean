import BanditRLProof.RL.TreeIdentification
open MeasureTheory ProbabilityTheory BanditRLProof.FiniteHorizonRL
noncomputable section
open BanditRLProof.LinearTree
namespace Tests.TreeIdentificationCanary

theorem pure_decoder {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (k : A) : mostLikely (Measure.dirac k) = k := by
  apply majority_unique
  norm_num [Measure.real]

theorem excludes_other {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (μ : Measure A) [IsProbabilityMeasure μ] (a k : A)
    (hk : (47:ℝ)/50 ≤ μ.real {k}) (ha : a ≠ k) : mostLikely μ ≠ a := by
  rw [majority_unique μ k (by linarith)]
  exact Ne.symm ha

theorem sharp_linear :
    (47/50:ℝ) * 1 + (1 - 47/50) * (1/6) = 1 - 1/20 ∧
    ∀ p : ℝ, p < 47/50 → p * 1 + (1 - p) * (1/6) < 1 - 1/20 := by
  constructor
  · norm_num
  · intro p hp
    linarith

theorem optimal_identified {A : Type*} [DecidableEq A] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace (PathState A)]
    [MeasurableSingletonClass (PathState A)] [Nonempty A]
    {d : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ) (hv : separated ρ v)
    (k : A) (H : ℕ) (hh : 0 < H) :
    let M := adjustedMDP ρ v k H
    let s : PathState A := some ⟨[],List.nodup_nil⟩
    mostLikely (M.optimalPolicy.actionKernel ⟨0,hh⟩ s) = k := by
  intro M s
  refine (identify_root ρ v hv k H hh M.optimalPolicy ?_).2
  rw [M.optimalPolicy_valueAt_eq_optimalValueAt]
  exact sub_le_self _ (by norm_num)

end Tests.TreeIdentificationCanary

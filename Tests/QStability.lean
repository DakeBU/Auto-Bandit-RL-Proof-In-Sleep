import BanditRLProof.RL.QStability

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped NNReal ENNReal
open BanditRLProof.RL.Covering
open BanditRLProof.RL.UniformLoss

namespace Tests.QStabilityCanary

theorem zero_budget {S A : Type*} {d : ℕ}
    (φ : S → A → EuclideanSpace ℝ (Fin d)) :
    weights φ 0 1 = {0} := by
  ext w
  constructor
  · intro h
    exact mem_singleton_iff.mpr (norm_le_zero_iff.mp h.1)
  · intro h
    rw [mem_singleton_iff.mp h]
    exact ⟨by simp,by simp⟩

theorem signed_sup {A : Type*} [Nonempty A] :
    |(⨆ _ : A, (-1:ℝ)) - ⨆ _ : A, (1:ℝ)| ≤ 2 :=
  (sup_gap (fun _ : A => (-1:ℝ)) (fun _ => 1) 1 2
    (by norm_num) (by norm_num) (by norm_num)).2

end Tests.QStabilityCanary

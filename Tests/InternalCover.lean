import BanditRLProof.RL.InternalCover
import Mathlib.Analysis.Normed.Ring.Basic

open Set Metric
open scoped NNReal ENNReal
open BanditRLProof.RL.Covering

namespace Tests.InternalCoverCanary

theorem outside_center :
    IsCover 1 ({0} : Set ℝ) {1} ∧ ¬ ({1} : Set ℝ) ⊆ {0} := by
  constructor
  · rw [(internal_cover _ _).1]
    simp
  simp

theorem empty_zero :
    IsLeast {k : ℕ∞ | ∃ N : Set ℝ, N ⊆ ∅ ∧ IsCover 0 ∅ N ∧ N.encard = k} 0 := by
  simpa only [Metric.coveringNumber_empty] using (internal_cover (∅ : Set ℝ) 0).2

end Tests.InternalCoverCanary

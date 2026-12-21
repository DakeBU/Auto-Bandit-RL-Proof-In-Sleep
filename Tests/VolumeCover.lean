import BanditRLProof.RL.VolumeCover

open Set Metric
open scoped NNReal ENNReal
open MeasureTheory
open BanditRLProof.RL.Covering

namespace Tests.VolumeCoverCanary

theorem radius_zero {F : Set ℝ} (h : F ⊆ closedBall 0 0) :
    coveringNumber 1 F ≠ ⊤ ∧ (coveringNumber 1 F).toNat ≤ 1 := by
  obtain ⟨_,hf,hb⟩ := volume_cover F 0 le_rfl h 1 one_pos
  refine ⟨hf,?_⟩
  simpa using hb

theorem dimension_zero (F : Set (EuclideanSpace ℝ (Fin 0)))
    (h : F ⊆ closedBall 0 1) :
    ∃ C : Finset (EuclideanSpace ℝ (Fin 0)), (C : Set _) ⊆ F ∧
      IsCover 3 F (C : Set _) ∧ C.card ≤ 1 := by
  obtain ⟨⟨C,hC,hc,hb⟩,_⟩ := volume_cover F 1 zero_le_one h 3 (by norm_num)
  exact ⟨C,hC,hc,by simpa using hb⟩

end Tests.VolumeCoverCanary

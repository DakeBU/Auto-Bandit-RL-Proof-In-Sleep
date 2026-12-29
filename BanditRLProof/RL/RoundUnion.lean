import BanditRLProof.RL.UniformNet
import Mathlib.Tactic.NormNum

/-!
Agarwal et al., June 27, 2026. Lemma 8.14, p. 105. Apply the existing finite intersection
bound to all pairs of rounds and stages, with no independence assumption.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem round_union :
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H T : ℕ) (δ : ℝ) (U : ℕ → ℕ → Set Ω), 0 < H → 0 < T → 0 < δ → δ < 1 →
    (∀ t < T, ∀ h < H, MeasurableSet (U t h) ∧
      ENNReal.ofReal (1-δ/(T*(H:ℝ))) ≤ P (U t h)) →
    let V := {ω | ∀ t < T, ∀ h < H, ω ∈ U t h}
    MeasurableSet V ∧ ENNReal.ofReal (1-δ) ≤ P V := by
  intro Ω _ P _ H T δ U hH hT hd _ hu V
  letI : NeZero T := ⟨ne_of_gt hT⟩
  letI : NeZero H := ⟨ne_of_gt hH⟩
  let E := fun i : Fin T × Fin H => U i.1 i.2
  have he : V = ⋂ i, E i := by
    ext ω
    rw [Set.mem_iInter]
    exact ⟨fun h i => h i.1 i.1.isLt i.2 i.2.isLt,
      fun h t ht k hk => h (⟨t,ht⟩,⟨k,hk⟩)⟩
  have hm (i : Fin T × Fin H) : MeasurableSet (E i) := (hu _ i.1.isLt _ i.2.isLt).1
  have hb (i : Fin T × Fin H) :
      P (E i)ᶜ ≤ ENNReal.ofReal (δ/Fintype.card (Fin T × Fin H)) := by
    have h := (hu _ i.1.isLt _ i.2.isLt).2
    rw [ENNReal.ofReal_sub _ (by positivity),ENNReal.ofReal_one] at h
    rw [prob_compl_eq_one_sub (hm i),Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
      Nat.cast_mul]
    exact tsub_le_iff_right.mpr ((tsub_le_iff_right.mp h).trans_eq (add_comm _ _))
  obtain ⟨A,_,ha,hv⟩ := UniformNoise.finite_intersection P δ hd E hm hb
    (fun _ => True) (Filter.Eventually.of_forall fun _ => trivial)
  rw [he]
  exact ⟨MeasurableSet.iInter hm,ha.trans (measure_mono fun ω h => Set.mem_iInter.mpr
    (hv ω h).2)⟩

end BanditRLProof.RL.BellmanRank

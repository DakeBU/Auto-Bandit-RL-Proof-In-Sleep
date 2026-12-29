import BanditRLProof.RL.InternalCover
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
Agarwal et al., June 27, 2026. Lemma A.13, p. 193. Bound the size of a finite internal net of any subset
of a ball. This lets the centers themselves obey parameter constraints on p. 194.
-/

open Set Metric
open scoped NNReal ENNReal
open MeasureTheory

noncomputable section

namespace BanditRLProof.RL.Covering

theorem finite_packing {E : Type*} [MetricSpace E] {F : Set E}
    (hb : TotallyBounded F) {ε : ℝ≥0} (he : 0 < ε) :
    packingNumber ε F ≠ ⊤ := by
  let r := ε / 2
  have hr : 0 < r := half_pos he
  obtain ⟨C,hf,hc⟩ := Metric.totallyBounded_iff.mp hb r (by exact_mod_cast hr)
  have hi : IsCover r F C := by
    rw [isCover_iff_subset_iUnion_closedBall]
    exact hc.trans (iUnion₂_mono fun _ _ => Metric.ball_subset_closedBall)
  have hp := packingNumber_two_mul_le_externalCoveringNumber r F
  rw [show 2*r = ε by exact mul_div_cancel₀ ε (by norm_num : (2:ℝ≥0) ≠ 0)] at hp
  exact ne_of_lt ((hp.trans hi.externalCoveringNumber_le_encard).trans_lt hf.encard_lt_top)

theorem finite_separated_net {E : Type*} [MetricSpace E] {F : Set E}
    (hb : TotallyBounded F) {ε : ℝ≥0} (he : 0 < ε) :
    ∃ C : Finset E, (C : Set E) ⊆ F ∧ IsCover ε F (C : Set E) ∧
      (C : Set E).Pairwise (fun x y => (ε : ℝ) < dist x y) := by
  classical
  have hp := finite_packing hb he
  have hf : (maximalSeparatedSet ε F).Finite := by
    by_contra hinf
    exact hp ((encard_maximalSeparatedSet hp).symm.trans (Set.encard_eq_top hinf))
  refine ⟨hf.toFinset,?_⟩
  rw [hf.coe_toFinset]
  refine ⟨maximalSeparatedSet_subset,isCover_maximalSeparatedSet hp,?_⟩
  intro x hx y hy hxy
  have h := isSeparated_maximalSeparatedSet hx hy hxy
  change (ε : ℝ≥0∞) < edist x y at h
  rw [edist_dist,ENNReal.coe_nnreal_eq,ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hxy)] at h
  exact h

theorem separated_volume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (C : Finset E) {R ε : ℝ} (hr : 0 ≤ R) (he : 0 < ε)
    (hs : (C : Set E) ⊆ closedBall 0 R)
    (hsep : (C : Set E).Pairwise (fun x y => ε < dist x y)) :
    (C.card : ℝ) ≤ (1 + 2 * R / ε) ^ Module.finrank ℝ E := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  have hε := half_pos he
  have hd : (C : Set E).PairwiseDisjoint (fun x => closedBall x (ε/2)) := by
    intro x hx y hy hxy
    apply closedBall_disjoint_closedBall
    rw [add_halves]
    exact hsep hx hy hxy
  have hb : (⋃ x ∈ C, closedBall x (ε/2)) ⊆ closedBall (0:E) (R+ε/2) := by
    refine iUnion₂_subset fun x hx z hz => ?_
    have hx' := Metric.mem_closedBall.mp (hs hx)
    have hz' := Metric.mem_closedBall.mp hz
    exact Metric.mem_closedBall.mpr ((dist_triangle z x 0).trans (by linarith only [hx',hz']))
  have hv := measureReal_mono (μ := μ) hb measure_closedBall_lt_top.ne
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_closedBall)
    (fun _ _ => measure_closedBall_lt_top.ne),Measure.addHaar_real_closedBall μ 0 (add_nonneg hr hε.le)] at hv
  simp only [Measure.addHaar_real_closedBall μ _ hε.le,Finset.sum_const,nsmul_eq_mul] at hv
  have hp : 0 < μ.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos μ _ one_pos).ne' measure_ball_ne_top
  rw [← mul_assoc] at hv
  have hv' := le_of_mul_le_mul_right hv hp
  rw [show 1 + 2 * R / ε = (R+ε/2)/(ε/2) by field_simp; ring, div_pow]
  exact (le_div_iff₀ (pow_pos hε _)).mpr hv'

theorem volume_cover :
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : Set E) (R : ℝ), 0 ≤ R → F ⊆ closedBall 0 R → ∀ ε : ℝ≥0, 0 < ε →
    (∃ C : Finset E, (C : Set E) ⊆ F ∧ IsCover ε F (C : Set E) ∧
      (C.card : ℝ) ≤ (1 + 2 * R / (ε : ℝ)) ^ Module.finrank ℝ E) ∧
    coveringNumber ε F ≠ ⊤ ∧
    ((coveringNumber ε F).toNat : ℝ) ≤ (1 + 2 * R / (ε : ℝ)) ^ Module.finrank ℝ E := by
  intro E inst ns fd F R hr hs ε he
  obtain ⟨C,hsub,hc,hsep⟩ :=
    finite_separated_net ((isCompact_closedBall (0:E) R).totallyBounded.subset hs) he
  have hb := separated_volume C hr (show 0 < (ε:ℝ) by exact_mod_cast he) (hsub.trans hs) hsep
  have hn := hc.coveringNumber_le_encard hsub
  rw [Set.encard_coe_eq_coe_finsetCard] at hn
  have ht : (C.card : ℕ∞) ≠ ⊤ := by simp
  refine ⟨⟨C,hsub,hc,hb⟩,ne_of_lt (hn.trans_lt (lt_top_iff_ne_top.mpr ht)),?_⟩
  have hn' := ENat.toNat_le_toNat hn ht
  simp only [ENat.toNat_coe] at hn'
  exact (Nat.cast_le.mpr hn').trans hb

end BanditRLProof.RL.Covering

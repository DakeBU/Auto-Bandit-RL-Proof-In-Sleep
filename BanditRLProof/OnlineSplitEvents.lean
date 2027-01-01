import BanditRLProof.OnlineTrainingEvent

/-!
Francesco Orabona, arXiv 1912.13213v10, the application after Theorem 3.17, printed pp. 27–29 and 31–32, PDF pp. 39–41 and 43–44.
Lift the training event to the product measure and intersect it with the joint validation event. A simultaneous comparison with each indexed risk gives the same comparison with the mean risk.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineLearning BanditRL.OnlineTraining BanditRL.OnlineSampling

noncomputable section
namespace BanditRL.OnlineRisk

theorem two_success_events {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    (A : Set Ω) (B : Set (Ω × Y)) (ha : MeasurableSet A) (hb : MeasurableSet B)
    (δ : ℝ) (hu : 1 - δ ≤ P.real A) (hv : 1 - δ ≤ (P.prod Q).real B) :
    MeasurableSet (Prod.fst ⁻¹' A ∩ B) ∧
      1 - 2 * δ ≤ (P.prod Q).real (Prod.fst ⁻¹' A ∩ B) := by
  refine ⟨(measurable_fst ha).inter hb,?_⟩
  have hfst : (P.prod Q).real (Prod.fst ⁻¹' A) = P.real A :=
    measurePreserving_fst.measureReal_preimage ha.nullMeasurableSet
  have hsum := measureReal_union_add_inter (μ := P.prod Q) (s := Prod.fst ⁻¹' A) hb
  have hle : (P.prod Q).real ((Prod.fst ⁻¹' A) ∪ B) ≤ 1 := measureReal_le_one
  linarith only [hsum,hle,hfst,hu,hv]

theorem compare_with_mean (n : ℕ) [NeZero n] (a : ℕ → ℝ) (y e : ℝ)
    (h : ∀ i : Fin n, y ≤ a i.val + e) :
    y ≤ (∑ i ∈ range n, a i) / (n:ℝ) + e := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  rw [← sub_le_iff_le_add, le_div_iff₀ hn]
  have hh := Finset.sum_le_sum (s := range n) (f := fun _ => y-e) (g := a)
    (fun i hi => sub_le_iff_le_add.mpr (h ⟨i,mem_range.mp hi⟩))
  simpa only [Finset.sum_const, card_range, nsmul_eq_mul, mul_comm (n:ℝ)] using hh

end BanditRL.OnlineRisk

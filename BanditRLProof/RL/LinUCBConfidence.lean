import BanditRLProof.RL.LinUCBRadius
import BanditRLProof.RL.PredictableSelfNormalized
import BanditRLProof.OFULConcreteHistoryRidgeSelection

/-!
Agarwal et al., June 27, 2026, Chapter 5, Proposition 5.7, pp. 69 and 71–72. All-time coverage for predictable features.
This uses the repaired timing of Lemma A.9. A measurable choice of actions is a premise.
-/

open MeasureTheory ProbabilityTheory Matrix BanditRLProof.OFUL
open scoped NNReal ENNReal

noncomputable section

namespace BanditRLProof.RL.LinUCB

theorem coverage_measurable {Ω : Type*} [m : MeasurableSpace Ω] {d : ℕ}
    (l : ℝ) (b : ℕ → ℝ) (u : Fin d → ℝ) (x : ℕ → Ω → Fin d → ℝ)
    (r : ℕ → Ω → ℝ) (hx : ∀ i j, Measurable (fun w => x i w j))
    (hr : ∀ i, Measurable (r i)) :
    MeasurableSet {w | ∀ n : ℕ, covered l b (fun i => x i w) (fun i => r i w) u n} := by
  simp only [Set.setOf_forall]
  refine MeasurableSet.iInter (fun n => ?_)
  let V := Matrix.scalar (Fin d) l
  let A := fun w => V + finiteHorizonFeatureGram x n w
  let v := fun w => finiteHorizonRidgeEstimate V x r n w - u
  have hm (j k : Fin d) : Measurable (fun w => A w j k) :=
    measurable_const.add (measurable_finiteHorizonFeatureGram_apply x hx n j k)
  have hv (j : Fin d) : Measurable (fun w => v w j) :=
    (measurable_finiteHorizonRidgeEstimate_apply V x r hx hr n j).sub measurable_const
  exact measurableSet_le (measurable_dotProduct_of_apply v (fun w => A w *ᵥ v w)
    hv (measurable_matrix_mulVec_apply_of_apply A v hm hv)) (measurable_const (a := b n))

theorem all_coverage :
  ∀ {Ω : Type*} [m : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ} (F : Filtration ℕ m)
    (s W B p : ℝ) (u : Fin d → ℝ) (x : ℕ → Ω → Fin d → ℝ) (r e : ℕ → Ω → ℝ),
    0 < d → 0 < s → 0 < W → 0 < p → p < 1 → euclideanLength u ≤ W →
    (∀ i j, StronglyMeasurable[F i] (fun w => x i w j)) →
    StronglyAdapted F (fun t w => match t with
      | 0 => 0
      | i+1 => e i w) →
    (∀ i, HasCondSubgaussianMGF (F i) (F.le i) (e i) (constantSquaredVarianceProxy s i) μ) →
    (∀ i, Measurable (r i)) →
    (∀ᵐ w ∂μ, ∀ i, x i w ⬝ᵥ x i w ≤ B^2 ∧ r i w = u ⬝ᵥ x i w + e i w) →
    let E := {w | ∀ n : ℕ,
      covered (s^2 / W^2) (radiusSq d s W B p) (fun i => x i w) (fun i => r i w) u n}
    MeasurableSet E ∧ ENNReal.ofReal (1-p) ≤ μ E := by
  intro Ω m std μ prob d F s W B p u x r e hd hs hW hp hp' hu hx he hc hr hpath E
  let l := s^2/W^2
  let V := Matrix.scalar (Fin d) l
  have hl : 0 < l := div_pos (sq_pos_of_pos hs) (sq_pos_of_pos hW)
  have hV : V.PosDef := scalarIdentity_posDef l hl
  refine ⟨coverage_measurable l (radiusSq d s W B p) u x r
    (fun i j => ((hx i j).mono (F.le i)).measurable) hr,?_⟩
  have h := BanditRLProof.RL.SelfNormalized.uniform μ V F x e s p hd hV hs hp hp' hx he hc
  apply h.trans
  apply measure_mono_ae
  filter_upwards [hpath] with w hw
  intro hgood n
  exact (local_coverage s W B p u (fun i => x i w) (fun i => r i w) (fun i => e i w)
    n hd hs hW hp hp' hu (fun i _ => (hw i).1) (fun i _ => (hw i).2) (hgood n).1).2

end BanditRLProof.RL.LinUCB

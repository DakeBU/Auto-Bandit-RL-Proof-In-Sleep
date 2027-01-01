import BanditRLProof.RL.CompensatedSum
import BanditRLProof.RL.BernsteinSum

/-!
Agarwal et al., June 27, 2026. Correction to Lemma A.7 on p. 190. Bound the joint event
using a deterministic cap, including zero cap or zero step bound.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.ScalarConcentration

theorem variance_choice (b e v : ℝ) (hb : 0 ≤ b) (he : 0 < e) (hv : 0 ≤ v)
    (hd : 0 < v+b*e/3) :
    ∃ t : ℝ, 0 ≤ t ∧ t*b < 3 ∧
      -t*e+t^2/(2*(1-t*b/3))*v = -(e^2)/(2*(v+b*e/3)) := by
  rcases hv.eq_or_lt with h|h
  · have hpos : 0 < b := by
      by_contra! h'
      rw [le_antisymm h' hb,← h] at hd
      norm_num at hd
    refine ⟨3/(2*b),by positivity,?_,?_⟩
    · rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
      linarith
    · rw [← h,mul_zero,add_zero,zero_add]
      field_simp
  · obtain ⟨ht,ha,hx⟩ := third_choice 1 b v e hb h he
    refine ⟨_,ht.le,ha,?_⟩
    rw [show 2*(v+b*e/3) = 2*v+(2/3)*b*e by ring]
    simpa only [one_mul] using hx

theorem freedman_bound :
  ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℕ mΩ) (n : ℕ) (X : ℕ → Ω → ℝ) (b : ℝ),
    0 ≤ b → (∀ i < n, Measurable[F (i+1)] (X i)) →
    (∀ i < n, Integrable (X i) P ∧ P[X i | F i] =ᵐ[P] (fun _ => 0)) →
    (∀ i < n, ∀ᵐ w ∂P, |X i w| ≤ b) →
    let S := fun w => ∑ i ∈ Finset.range n, X i w
    let V := fun w => ∑ i ∈ Finset.range n, P[fun a => X i a ^ 2 | F i] w
    ∀ e v : ℝ, 0 < e → 0 ≤ v →
    let z := if v+b*e/3 = 0 then (0:ℝ) else Real.exp (-(e^2)/(2*(v+b*e/3)))
    P.real {w | e ≤ S w ∧ V w ≤ v} ≤ z ∧
      ((∀ᵐ w ∂P, V w ≤ v) → P.real {w | e ≤ S w} ≤ z) := by
  intro Ω _ P _ F n X b hb hx hh ha S V e v he hv z
  have hj : P.real {w | e ≤ S w ∧ V w ≤ v} ≤ z := by
    rcases eq_or_lt_of_le (by positivity : 0 ≤ v+b*e/3) with hd|hd
    · have hb0 : b = 0 := by
        by_contra h
        have hp : 0 < b := lt_of_le_of_ne hb (Ne.symm h)
        exact (show 0 < v+b*e/3 by positivity).ne hd
      have hsum : ∀ᵐ w ∂P, S w = 0 := by
        have hz (i : ℕ) : ∀ᵐ w ∂P, i < n → X i w = 0 := by
          by_cases hi : i < n
          · filter_upwards [ha i hi] with w hw _
            exact abs_nonpos_iff.mp (hw.trans hb0.le)
          · exact Filter.Eventually.of_forall fun _ h => (hi h).elim
        filter_upwards [ae_all_iff.mpr hz] with w hw
        exact Finset.sum_eq_zero (fun i hi => hw i (Finset.mem_range.mp hi))
      rw [show z = 0 by simp only [z,if_pos hd.symm]]
      apply le_of_eq
      rw [measureReal_eq_zero_iff,measure_eq_zero_iff_ae_notMem]
      filter_upwards [hsum] with w hw
      simp [hw,he.not_ge]
    · obtain ⟨t,ht,hr,heq⟩ := variance_choice b e v hb he hv hd
      obtain ⟨hi,hm⟩ := compensated_moment P F n X b hb hx hh ha t ht hr
      have hc : 0 ≤ t^2/(2*(1-t*b/3)) := div_nonneg (sq_nonneg _) (by linarith)
      unfold z
      rw [if_neg hd.ne',← heq]
      exact joint_exponential P S V e v t _ ht hc hi hm
  refine ⟨hj,fun h => ?_⟩
  have heq : {w | e ≤ S w} =ᵐ[P] {w | e ≤ S w ∧ V w ≤ v} := by
    filter_upwards [h] with w hw
    change (e ≤ S w) = (e ≤ S w ∧ V w ≤ v)
    simp [hw]
  rw [measureReal_congr heq]
  exact hj

end BanditRLProof.RL.ScalarConcentration

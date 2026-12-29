import BanditRLProof.RL.VarianceAdjustment
import BanditRLProof.RL.FilteredTilts

/-!
Agarwal et al., June 27, 2026. Correction to Lemma A.7 on p. 190. Keep the random
predictable variation inside the exponential moment.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.ScalarConcentration

theorem compensated_moment :
  ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℕ mΩ) (n : ℕ) (X : ℕ → Ω → ℝ) (b : ℝ),
    0 ≤ b → (∀ i < n, Measurable[F (i+1)] (X i)) →
    (∀ i < n, Integrable (X i) P ∧ P[X i | F i] =ᵐ[P] (fun _ => 0)) →
    (∀ i < n, ∀ᵐ w ∂P, |X i w| ≤ b) →
    let S := fun w => ∑ i ∈ Finset.range n, X i w
    let V := fun w => ∑ i ∈ Finset.range n, P[fun a => X i a ^ 2 | F i] w
    ∀ t : ℝ, 0 ≤ t → t*b < 3 →
    let c := t^2/(2*(1-t*b/3))
    Integrable (fun w => Real.exp (t*S w-c*V w)) P ∧
      (∫ w, Real.exp (t*S w-c*V w) ∂P) ≤ 1 := by
  intro Ω mΩ P _ F n X b hb hx hh ha S V t ht hr c
  let A := fun i => P[fun w => X i w ^ 2 | F i]
  let Y := fun i w => t*X i w-c*A i w
  have hm (i) (h : i < n) : Measurable[F (i+1)] (Y i) := by
    have hv : Measurable[F i] (A i) := stronglyMeasurable_condExp.measurable
    exact (measurable_const.mul (hx i h)).sub
      (measurable_const.mul (hv.mono (F.mono (Nat.le_succ i)) le_rfl))
  have hu (i) (h : i < n) := adjusted_step P (F i) (F.le i) (X i) b t
    ((hx i h).mono (F.le _) le_rfl) (hh i h).1 (ha i h) (hh i h).2 hb ht hr
  have hs := filtered_tilts P F n Y 1 (fun _ => 0) hm (fun i h => (hu i h).1)
    (fun i h => by simpa only [one_mul,Real.exp_zero] using (hu i h).2)
  have he (w : Ω) : (∑ i ∈ Finset.range n, Y i w) = t*S w-c*V w := by
    simp only [Y,S,V,A,Finset.sum_sub_distrib,Finset.mul_sum]
  constructor
  · simpa only [one_mul,he] using hs.integrable_exp_mul 1
  · simpa only [mgf,one_mul,he,Finset.sum_const_zero,Real.exp_zero] using hs.mgf_le

theorem joint_exponential {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S V : Ω → ℝ) (e v t c : ℝ)
    (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hi : Integrable (fun w => Real.exp (t*S w-c*V w)) P)
    (hm : (∫ w, Real.exp (t*S w-c*V w) ∂P) ≤ 1) :
    P.real {w | e ≤ S w ∧ V w ≤ v} ≤ Real.exp (-t*e+c*v) := by
  let Y := fun w => t*S w-c*V w
  have hu := measure_ge_le_exp_mul_mgf (X := Y) (t*e-c*v) (by norm_num : (0:ℝ) ≤ 1)
    (μ := P) (by simpa only [one_mul,Y] using hi)
  have hs : {w | e ≤ S w ∧ V w ≤ v} ⊆ {w | t*e-c*v ≤ Y w} :=
    fun w hw => sub_le_sub (mul_le_mul_of_nonneg_left hw.1 ht)
      (mul_le_mul_of_nonneg_left hw.2 hc)
  have hg : mgf Y P 1 ≤ 1 := by simpa only [mgf,one_mul,Y] using hm
  refine (measureReal_mono hs).trans (hu.trans ?_)
  refine (mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le).trans ?_
  rw [mul_one,show -1*(t*e-c*v) = -t*e+c*v by ring]

end BanditRLProof.RL.ScalarConcentration

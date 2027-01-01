import BanditRLProof.RL.BernsteinSum

/-!
Agarwal et al., June 27, 2026. Lemma A.6 on p. 190. Center each observation, use both signs
and treat zero variance by almost sure constancy.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.ScalarConcentration

theorem bounded_shift {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (b m : ℝ) (hm : Measurable X)
    (hb : ∀ᵐ w ∂P, |X w - m| ≤ b) : MemLp X 2 P := by
  have h := bounded_square P (fun w => X w-m) b (by fun_prop) hb
  simpa only [Pi.add_def,sub_add_cancel] using h.add (memLp_const m)

theorem zero_variance_average {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (hn : 1 ≤ n) (X : Fin n → Ω → ℝ)
    (b m : ℝ) (hm : ∀ i, Measurable (X i)) (he : ∀ i, P[X i] = m)
    (hv : ∀ i, Var[X i; P] ≤ 0) (hb : ∀ i, ∀ᵐ w ∂P, |X i w-m| ≤ b) :
    ∀ᵐ w ∂P, (∑ i, X i w)/n = m := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hx (i) : ∀ᵐ w ∂P, X i w = m := by
    rw [← he i]
    exact ae_eq_integral_of_variance_eq_zero (bounded_shift P _ b m (hm i) (hb i))
      (le_antisymm (hv i) (variance_nonneg _ _))
  filter_upwards [ae_all_iff.mpr hx] with w hw
  simp only [hw,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem bernstein_upper {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (hn : 1 ≤ n) (X : Fin n → Ω → ℝ)
    (b s m : ℝ) (hb : 0 ≤ b) (hi : iIndepFun X P) (hm : ∀ i, Measurable (X i))
    (he : ∀ i, P[X i] = m) (hv : ∀ i, Var[X i; P] ≤ s^2)
    (ha : ∀ i, ∀ᵐ w ∂P, |X i w-m| ≤ b) (e : ℝ) (hp : 0 < e) :
    P.real {w | e ≤ (∑ i, X i w)/n - m} ≤
      if 2*s^2+(2/3)*b*e = 0 then (0:ℝ)
      else Real.exp (-((n:ℝ)*e^2)/(2*s^2+(2/3)*b*e)) := by
  rcases eq_or_lt_of_le (sq_nonneg s) with h|h
  · have hz := zero_variance_average P n hn X b m hm he (fun i => (hv i).trans h.ge) ha
    refine le_trans (le_of_eq ?_) (b := (0:ℝ)) (by split <;> positivity)
    rw [measureReal_eq_zero_iff,measure_eq_zero_iff_ae_notMem]
    filter_upwards [hz] with w hw
    simp [hw,hp.not_ge]
  · have hd : 0 < 2*s^2+(2/3)*b*e := by positivity
    rw [if_neg hd.ne']
    let Y := fun i w => X i w-m
    have hY : iIndepFun Y P := hi.comp (fun _ x => x-m) (fun _ => by fun_prop)
    have hm' (i) : Measurable (Y i) := (hm i).sub measurable_const
    have h0 (i) : P[Y i] = 0 := by
      have hx := (bounded_shift P _ b m (hm i) (ha i)).integrable (by norm_num)
      unfold Y
      rw [integral_sub hx (integrable_const _),he,integral_const,probReal_univ,one_smul,sub_self]
    have h2 (i) : (∫ w, (Y i w)^2 ∂P) ≤ s^2 := by
      simpa only [variance_eq_integral (hm i).aemeasurable,he,Y] using hv i
    refine (measureReal_mono ?_).trans (bernstein_sum P n hn Y b _ hb h hY hm' ha h0 h2 e hp)
    intro w hw
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
    change e ≤ (∑ i, (X i w-m))/n
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,sub_div,mul_div_cancel_left₀ _ hn'.ne']
    exact hw

theorem bernstein_tails :
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ), 1 ≤ n → ∀ (X : Fin n → Ω → ℝ) (b s m : ℝ), 0 ≤ b →
    iIndepFun X P → (∀ i, Measurable (X i)) →
    (∀ i, P[X i] = m) → (∀ i, Var[X i; P] ≤ s^2) →
    (∀ i, ∀ᵐ w ∂P, |X i w - m| ≤ b) →
    let Z := fun w => (∑ i, X i w)/n
    ∀ e : ℝ, 0 < e →
    let z := if 2*s^2+(2/3)*b*e = 0 then (0:ℝ)
      else Real.exp (-((n:ℝ)*e^2)/(2*s^2+(2/3)*b*e))
    P.real {w | e ≤ Z w - m} ≤ z ∧ P.real {w | e ≤ m - Z w} ≤ z ∧
      P.real {w | e ≤ |Z w - m|} ≤ 2*z := by
  intro Ω _ P _ n hn X b s m hb hi hm he hv ha Z e hp z
  have hu := bernstein_upper P n hn X b s m hb hi hm he hv ha e hp
  let Y := fun i w => -X i w
  have hy : iIndepFun Y P := hi.comp (fun _ x => -x) (fun _ => by fun_prop)
  have hl := bernstein_upper P n hn Y b s (-m) hb hy (fun i => (hm i).neg)
    (fun i => by simp only [Y,integral_neg,he])
    (fun i => by simpa only [Y,variance_fun_neg] using hv i)
    (fun i => by
      filter_upwards [ha i] with w hw
      simpa only [Y,neg_sub_neg,abs_sub_comm m] using hw) e hp
  have hr : P.real {w | e ≤ m-Z w} ≤ z := by
    simpa only [Y,Finset.sum_neg_distrib,neg_div,neg_sub_neg,Z,z] using hl
  refine ⟨hu,hr,?_⟩
  have hs : {w | e ≤ |Z w-m|} ⊆ {w | e ≤ Z w-m} ∪ {w | e ≤ m-Z w} := by
    intro w hw
    change e ≤ |Z w-m| at hw
    rw [abs_eq_max_neg,le_max_iff,neg_sub] at hw
    exact hw
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    ((add_le_add hu hr).trans (two_mul z).symm.le))

end BanditRLProof.RL.ScalarConcentration

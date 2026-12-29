import BanditRLProof.RL.BernsteinMoment
import Mathlib.Tactic.FieldSimp

/-!
Agarwal et al., June 27, 2026. Lemma A.6 on p. 190. Select an admissible exponential
parameter and combine independent moment estimates.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.ScalarConcentration

theorem third_choice (n b v e : ℝ) (hb : 0 ≤ b) (hv : 0 < v) (he : 0 < e) :
    let t := e / (v+b*e/3)
    0 < t ∧ t*b < 3 ∧
      -t*(n*e) + n*(t^2/(2*(1-t*b/3))*v) = -(n*e^2)/(2*v+(2/3)*b*e) := by
  intro t
  have hd : 0 < v+b*e/3 := by positivity
  have ht : 0 < t := div_pos he hd
  have hi : t*b < 3 := by
    unfold t
    rw [div_mul_eq_mul_div,div_lt_iff₀ hd]
    linarith
  have hh : 1-t*b/3 = v/(v+b*e/3) := by
    unfold t
    field_simp
    ring
  refine ⟨ht,hi,?_⟩
  rw [hh,show 2*v+(2/3)*b*e = 2*(v+b*e/3) by ring]
  unfold t
  field_simp
  ring

theorem bernstein_sum :
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ), 1 ≤ n → ∀ (Y : Fin n → Ω → ℝ) (b v : ℝ), 0 ≤ b → 0 < v →
    iIndepFun Y P → (∀ i, Measurable (Y i)) →
    (∀ i, ∀ᵐ w ∂P, |Y i w| ≤ b) → (∀ i, P[Y i] = 0) →
    (∀ i, (∫ w, Y i w ^ 2 ∂P) ≤ v) →
    ∀ e : ℝ, 0 < e →
      P.real {w | e ≤ (∑ i, Y i w)/n} ≤
        Real.exp (-((n:ℝ)*e^2)/(2*v+(2/3)*b*e)) := by
  intro Ω _ P _ n hn Y b v hb hv hi hm ha hz h2 e he
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  let t := e/(v+b*e/3)
  obtain ⟨ht,hd,hx⟩ := third_choice (n:ℝ) b v e hb hv he
  let c := t^2 / (2*(1-t*b/3))*v
  have hmg (i) : mgf (Y i) P t ≤ Real.exp c :=
    bernstein_moment P _ b v t (hm i).aemeasurable (ha i) (hz i) (h2 i) ht.le hd
  have hint (i) : Integrable (fun w => Real.exp (t * Y i w)) P :=
    integrable_exp_mul_of_le t b ht.le (hm i).aemeasurable
      ((ha i).mono fun w hw => (le_abs_self _).trans hw)
  have hc := measure_ge_le_exp_mul_mgf ((n:ℝ)*e) ht.le
    (hi.integrable_exp_mul_sum hm (s := Finset.univ) (fun i _ => hint i))
  refine le_trans (measureReal_mono ?_) (le_trans hc ?_)
  · intro w hw
    change e ≤ (∑ i, Y i w)/n at hw
    change (n:ℝ)*e ≤ (∑ i, Y i) w
    rw [Finset.sum_apply,mul_comm]
    exact (le_div_iff₀ hn').mp hw
  · rw [hi.mgf_sum hm]
    refine le_trans (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod (fun i _ => mgf_nonneg) (fun i _ => hmg i)) (Real.exp_pos _).le) ?_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Real.exp_nat_mul,← Real.exp_add]
    exact (congrArg Real.exp hx).le

end BanditRLProof.RL.ScalarConcentration

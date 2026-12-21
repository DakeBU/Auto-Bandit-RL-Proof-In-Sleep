import BanditRLProof.RL.BernsteinAverage

/-!
Agarwal et al., June 27, 2026. Lemma A.6 on p. 190. Invert the two-sided tail estimate
with the linear correction outside the square root.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.ScalarConcentration

theorem bernstein_invert (n b v d : ℝ) (hn : 0 < n) (hb : 0 ≤ b)
    (hv : 0 < v) (hd : 0 < d) (hd' : d < 1) :
    let r := Real.sqrt (2*v*Real.log (2/d)/n) + 2*b*Real.log (2/d)/(3*n)
    0 < r ∧ 2*Real.exp (-(n*r^2)/(2*v+(2/3)*b*r)) ≤ d := by
  intro r
  let L := Real.log (2/d)
  let a := Real.sqrt (2*v*L/n)
  let u := 2*b*L/(3*n)
  have hL : 0 < L := Real.log_pos ((one_lt_div hd).mpr (by linarith))
  have ha : 0 < a := by unfold a;positivity
  have hu : 0 ≤ u := by unfold u;positivity
  have he : r = a+u := rfl
  have hr : 0 < r := he.symm ▸ add_pos_of_pos_of_nonneg ha hu
  have h1 : n*a^2 = 2*v*L := by
    unfold a
    rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hn.ne']
  have h2 : n*u = (2/3)*b*L := by
    unfold u
    field_simp
  have h3 : L*(2*v+(2/3)*b*r) ≤ n*r^2 := by
    rw [he]
    nlinarith only [h1,congrArg (fun x => x*(a+u)) h2,
      show 0 ≤ n*a*u by positivity]
  have h4 : -(n*r^2)/(2*v+(2/3)*b*r) ≤ -L := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [h3]
  refine ⟨hr,(mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h4) (by norm_num : (0:ℝ) ≤ 2)).trans ?_⟩
  unfold L
  rw [Real.exp_neg,Real.exp_log (by positivity)]
  exact le_of_eq (by field_simp)

theorem bernstein_radius :
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ), 1 ≤ n → ∀ (X : Fin n → Ω → ℝ) (b s m : ℝ), 0 ≤ b →
    iIndepFun X P → (∀ i, Measurable (X i)) →
    (∀ i, P[X i] = m) → (∀ i, Var[X i; P] ≤ s^2) →
    (∀ i, ∀ᵐ w ∂P, |X i w - m| ≤ b) →
    let Z := fun w => (∑ i, X i w)/n
    ∀ d : ℝ, 0 < d → d < 1 →
      1-d ≤ P.real {w | |Z w - m| ≤ Real.sqrt (2*s^2*Real.log (2/d)/n) +
        2*b*Real.log (2/d)/(3*n)} := by
  intro Ω _ P _ n hn X b s m hb hi hm he hv ha Z d hd hd'
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  let r := Real.sqrt (2*s^2*Real.log (2/d)/n)+2*b*Real.log (2/d)/(3*n)
  rcases eq_or_lt_of_le (sq_nonneg s) with h|h
  · have hz := zero_variance_average P n hn X b m hm he (fun i => (hv i).trans h.ge) ha
    have hL : 0 < Real.log (2/d) := Real.log_pos ((one_lt_div hd).mpr (by linarith))
    have hr : 0 ≤ r := by unfold r;positivity
    have hs : {w | |Z w-m| ≤ r} =ᵐ[P] (univ : Set Ω) := by
      filter_upwards [hz] with w hw
      change (|Z w-m| ≤ r) = True
      simp [Z,hw,hr]
    change 1-d ≤ P.real {w | |Z w-m| ≤ r}
    rw [measureReal_congr hs,probReal_univ]
    linarith
  · obtain ⟨hr,hc⟩ := bernstein_invert n b (s^2) d hn' hb h hd hd'
    have hr' : 0 < r := hr
    have hz : 0 < 2*s^2+(2/3)*b*r := by positivity
    have ht := (bernstein_tails P n hn X b s m hb hi hm he hv ha r hr').2.2
    rw [if_neg hz.ne'] at ht
    let S := {w | |Z w-m| ≤ r}
    let T := {w | r ≤ |Z w-m|}
    have heq : S ∪ T = univ := eq_univ_of_forall (fun w => le_total |Z w-m| r)
    have hu := measureReal_union_le (μ := P) S T
    rw [heq,probReal_univ] at hu
    have ht' : P.real T ≤ d := ht.trans hc
    change 1-d ≤ P.real S
    linarith only [hu,ht']

end BanditRLProof.RL.ScalarConcentration

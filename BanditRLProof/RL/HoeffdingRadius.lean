import BanditRLProof.RL.BoundedAverage

/-!
Agarwal et al., June 27, 2026. Lemma A.1 on p. 189. Invert the absolute-deviation bound and
handle an interval of zero width by almost sure equality.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.ScalarConcentration

theorem radius_exponent (n w d : ℝ) (hn : 0 < n) (hw : 0 < w) (hd : 0 < d)
    (hd' : d < 1) :
    let r := w * Real.sqrt (Real.log (2/d)/(2*n))
    0 < r ∧ 2 * Real.exp (-(2*n*r^2)/w^2) = d := by
  intro r
  have hp : 0 < Real.log (2/d) :=
    Real.log_pos ((one_lt_div hd).mpr (by linarith))
  have hs : 0 < Real.log (2/d)/(2*n) := by positivity
  refine ⟨by unfold r;positivity,?_⟩
  have he : -(2*n*r^2)/w^2 = -Real.log (2/d) := by
    unfold r
    rw [mul_pow,Real.sq_sqrt hs.le]
    field_simp
  rw [he,Real.exp_neg,Real.exp_log (by positivity)]
  field_simp

theorem average_radius :
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ), 1 ≤ n → ∀ (X : Fin n → Ω → ℝ) (a b m : ℝ), a ≤ b →
    iIndepFun X P → (∀ i, AEMeasurable (X i) P) →
    (∀ i, ∀ᵐ w ∂P, X i w ∈ Icc a b) → (∀ i, P[X i] = m) →
    let Z := fun w => (∑ i, X i w)/n
    ∀ d : ℝ, 0 < d → d < 1 →
      1-d ≤ P.real {w | |Z w-m| ≤ (b-a) * Real.sqrt (Real.log (2/d)/(2*(n:ℝ)))} := by
  intro Ω _ P _ n hn X a b m hab hi hm hb he Z d hd hd'
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  let r := (b-a) * Real.sqrt (Real.log (2/d)/(2*(n:ℝ)))
  rcases hab.eq_or_lt with hw | hw
  · have hu := average_proxy P n hn X a b m hi hm hb he
    simp only [hw,sub_self,zero_pow (by decide : 2 ≠ 0),zero_div,Real.toNNReal_zero] at hu
    have hs : {w | |Z w-m| ≤ r} =ᵐ[P] (univ : Set Ω) := by
      filter_upwards [hu.ae_eq_zero_of_hasSubgaussianMGF_zero] with w hx
      change Z w - m = 0 at hx
      change (|Z w-m| ≤ r) = True
      simp [hx,r,hw]
    change 1-d ≤ P.real {w | |Z w-m| ≤ r}
    rw [measureReal_congr hs,probReal_univ]
    linarith
  · obtain ⟨hr,hc⟩ := radius_exponent n (b-a) d hn' (sub_pos.mpr hw) hd hd'
    have ht := ((average_tails P n hn X a b m hw.le hi hm hb he r hr).1 hw).2.2
    let S := {w | |Z w-m| ≤ r}
    let T := {w | r ≤ |Z w-m|}
    have heq : S ∪ T = univ := eq_univ_of_forall (fun w => le_total |Z w-m| r)
    have hu := measureReal_union_le (μ := P) S T
    rw [heq,probReal_univ] at hu
    have ht' : P.real T ≤ d := ht.trans hc.le
    change 1-d ≤ P.real S
    linarith

end BanditRLProof.RL.ScalarConcentration

import BanditRLProof.OFULFiniteActionOptimism

/-!
Agarwal et al., June 27, 2026, Section 5.2, pp. 67–69. A one-step obstruction for arbitrarily small positive noise proxies.
The uniform constant is chosen before the scale. The rewards have zero noise.
-/

open MeasureTheory Matrix BanditRLProof.OFUL

noncomputable section

namespace BanditRLProof.RL.LinUCB

/-- Two scalar actions, zero and one. -/
def allowed (x : ℝ) : Prop := x = 0 ∨ x = 1

/-- Mean reward for the coefficient minus one. -/
def signal (x : ℝ) : ℝ := -1 * x

/-- Deterministic observation on a singleton probability space. -/
def paid (x : ℝ) (_ : Unit) : ℝ := -x

/-- Initial squared confidence radius at failure level one half. -/
def initial (s : ℝ) : ℝ := s^2 * (2 + 8 * Real.log 8)

/-- Initial scalar optimistic score with regularizer equal to the scale squared. -/
def value (s x : ℝ) : ℝ :=
  ((s^2)⁻¹ * 0) * x + Real.sqrt (initial s) * Real.sqrt (x * ((s^2)⁻¹ * x))

/-- Membership and maximization over both actions. -/
def chosen (s x : ℝ) : Prop :=
  allowed x ∧ ∀ y, allowed y → value s y ≤ value s x

/-- Claimed allowance at the first horizon with unit dimension and unit bounds. -/
def expense (C s : ℝ) : ℝ := C * s * (Real.log (1 + 1 / s^2) + Real.log 8)

theorem one_choice :
  ∀ s : ℝ, 0 < s →
    (0 < initial s ∧ s^2 ≤ initial s) ∧
    (∀ x, chosen s x ↔ x = 1) ∧
    (∀ y, allowed y → |y| ≤ 1 ∧ |signal y| ≤ 1 ∧ signal y ≤ signal 0) ∧
    (∀ x, chosen s x → signal 0 - signal x = 1) := by
  intro s hs
  have hl : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hp : 0 < initial s := by unfold initial; positivity
  have hb : s^2 ≤ initial s := by
    unfold initial
    exact le_mul_of_one_le_right (sq_nonneg s) (by linarith)
  have h0 : value s 0 = 0 := by simp [value]
  have hv : 0 < value s 1 := by
    simp only [value, mul_zero, zero_add, mul_one, one_mul]
    positivity
  have hc : ∀ x, chosen s x ↔ x = 1 := by
    intro x
    constructor
    · rintro ⟨(rfl|rfl), hm⟩
      · exact False.elim ((not_le.mpr (show value s 0 < value s 1 by linarith)) (hm 1 (Or.inr rfl)))
      · rfl
    · rintro rfl
      refine ⟨Or.inr rfl, ?_⟩
      rintro y (rfl|rfl)
      · exact h0.le.trans hv.le
      · exact le_rfl
  refine ⟨⟨hp,hb⟩, hc, ?_, ?_⟩
  · rintro y (rfl|rfl) <;> norm_num [signal]
  · intro x hx
    rw [(hc x).mp hx]
    norm_num [signal]

theorem no_noise :
  ∀ x, allowed x →
    (∀ w, paid x w ∈ Set.Icc (-1:ℝ) 1) ∧
    (∫ w, paid x w ∂(Measure.dirac ())) = signal x ∧
    ∀ u q : ℝ, 0 ≤ q → (∫ w, Real.exp (u * (paid x w - signal x)) ∂(Measure.dirac ())) ≤
      Real.exp (u^2 * q / 2) := by
  intro x hx
  refine ⟨?_, ?_, ?_⟩
  · intro w
    rcases hx with rfl|rfl <;> norm_num [paid, Set.mem_Icc]
  · rw [integral_dirac]
    simp [signal, paid]
  · intro u q hq
    rw [integral_dirac]
    simp only [paid, signal, neg_one_mul, sub_self, mul_zero, Real.exp_zero]
    exact Real.one_le_exp_iff.mpr (by positivity)

theorem small_scale (C : ℝ) (hC : 0 < C) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ initial s < 1 ∧ expense C s < 1 := by
  let n := 10 + 16 * C
  have hn : 10 < n := by unfold n; linarith
  have hpos : 0 < n := by linarith
  have hsq : 100 < n^2 := by nlinarith
  have hfour : 10000 < n^4 := by
    rw [show n^4 = (n^2)^2 by ring]
    nlinarith
  have h8 : Real.log 8 ≤ 7 := by
    simpa using (Real.log_le_sub_one_of_pos (show (0:ℝ) < 8 by norm_num)).trans
      (show (8:ℝ) - 1 ≤ 7 by norm_num)
  have hlog : Real.log (1 + n^4) + Real.log 8 ≤ 16*n := by
    have hle : 1 + n^4 ≤ (2*n)^4 := by nlinarith
    have h := Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_le_sub_one_of_pos (show 0 < 2*n by positivity)]
  refine ⟨1/n^2,by positivity, (div_le_one (by positivity)).mpr (by linarith), ?_, ?_⟩
  · unfold initial
    rw [div_pow, one_pow, ← pow_mul, show 2*2 = (4:ℕ) by rfl, one_div, inv_mul_lt_iff₀ (by positivity)]
    linarith
  · unfold expense
    have hid : (1:ℝ) / (1/n^2)^2 = n^4 := by
      rw [div_pow, one_pow, one_div, one_div, inv_inv, ← pow_mul]
    rw [hid, ← mul_div_assoc, mul_one, div_mul_eq_mul_div, div_lt_one (by positivity)]
    exact (mul_le_mul_of_nonneg_left hlog hC.le).trans_lt
      (by nlinarith [show 16*C < n by unfold n; linarith])

theorem first_obstruction :
  ∀ C : ℝ, 0 < C → ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ initial s < 1 ∧ expense C s < 1 ∧
    chosen s 1 ∧ ∀ x : Unit → ℝ, (∀ w, chosen s (x w)) →
      (Measure.dirac ()) {w | expense C s < signal 0 - signal (x w)} = 1 := by
  intro C hC
  obtain ⟨s, hs, h1, hi, he⟩ := small_scale C hC
  obtain ⟨_,hc,_,hgap⟩ := one_choice s hs
  refine ⟨s,hs,h1,hi,he,(hc 1).mpr rfl,?_⟩
  intro x hx
  have hf : {w | expense C s < signal 0 - signal (x w)} = Set.univ := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    rw [hgap _ (hx w)]
    exact he
  rw [hf, measure_univ]

end BanditRLProof.RL.LinUCB

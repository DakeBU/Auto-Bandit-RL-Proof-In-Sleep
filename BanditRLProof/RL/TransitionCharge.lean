import BanditRLProof.RL.CoordinateEvent

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 80-81.
Control a nonnegative test by its true row mean divided by the horizon and an explicit remainder.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory ProbabilityTheory BanditRLProof.RL.ScalarConcentration

noncomputable section

namespace BanditRLProof.RL.TabularExploration

def rowCorrection (H S : ℕ) (L : ℝ) (n : ℕ) : ℝ :=
  5 * (H:ℝ)^2 * S * L / ((n:ℝ)+1)

theorem root_charge (p r H : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r) (hh : 0 < H) :
    2 * Real.sqrt (p*r) ≤ p/H + H*r := by
  have h : 0 ≤ (Real.sqrt (p*r) - H*r)^2 := sq_nonneg _
  by_cases hz : r = 0
  · simp only [hz,mul_zero,Real.sqrt_zero,add_zero]
    exact div_nonneg hp hh.le
  · have pos : 0 < H*r := mul_pos hh (lt_of_le_of_ne hr (Ne.symm hz))
    apply le_of_mul_le_mul_right _ pos
    have step : p/H * (H*r) = p*r := by field_simp
    rw [add_mul,step]
    nlinarith only [h,Real.sq_sqrt (mul_nonneg hp hr)]

theorem bounded_charge (p L y : ℝ) (H n : ℕ) (hp : 0 ≤ p) (hl : 0 ≤ L)
    (hH : 0 < H) (hy : y ∈ Set.Icc 0 (H:ℝ)) :
    coordinateRadius p L n * y ≤ p*y/H + 5 * (H:ℝ)^2 * L / ((n:ℝ)+1) := by
  let r := L / ((n:ℝ)+1)
  have hr : 0 ≤ r := by unfold r; positivity
  have h : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hz : 0 < (H:ℝ) := by linarith
  have a := root_charge p r H hp hr hz
  have e : coordinateRadius p L n = 2 * Real.sqrt (p*r) + 4*r := by
    unfold coordinateRadius r
    rw [mul_div_assoc,mul_div_assoc]
  rw [e]
  calc
    _ ≤ (p/H + H*r + 4*r) * y := by gcongr; exact hy.1
    _ = p*y/H + ((H:ℝ)+4)*r*y := by ring
    _ ≤ p*y/H + ((H:ℝ)+4)*r*H := by gcongr; exact hy.2
    _ ≤ p*y/H + (5*(H:ℝ))*r*H := by gcongr; linarith
    _ = _ := by unfold r; ring

theorem coordinate_sum {S : ℕ} (p f : Fin S → ℝ) (L : ℝ) (H n : ℕ)
    (hp : ∀ z, 0 ≤ p z) (hl : 0 ≤ L) (hH : 0 < H) (hf : ∀ z, f z ∈ Set.Icc 0 (H:ℝ)) :
    (∑ z, coordinateRadius (p z) L n * f z) ≤
      (∑ z, p z * f z) / H + rowCorrection H S L n := by
  refine (sum_le_sum (s := univ) (fun z _ =>
    bounded_charge (p z) L (f z) H n (hp z) hl hH (hf z))).trans ?_
  rw [sum_add_distrib,← sum_div,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold rowCorrection
  exact le_of_eq (by ring)

theorem lemma_6_9 {S : ℕ} (ν : Measure (Fin S)) [IsProbabilityMeasure ν]
    (q f : Fin S → ℝ) (L : ℝ) (H n : ℕ) (hl : 0 ≤ L) (hH : 0 < H)
    (he : ∀ z, |q z - ν.real {z}| ≤ coordinateRadius (ν.real {z}) L n)
    (hf : ∀ z, f z ∈ Set.Icc 0 (H:ℝ)) :
    |(∑ z, q z * f z) - ∫ z, f z ∂ν| ≤ (∫ z, f z ∂ν) / H + rowCorrection H S L n := by
  have b := coordinate_sum (fun z => ν.real {z}) f L H n
    (fun _ => measureReal_nonneg) hl hH hf
  rw [integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ b)
  refine sum_le_sum fun z _ => ?_
  rw [← sub_mul,abs_mul,abs_of_nonneg (hf z).1]
  exact mul_le_mul_of_nonneg_right (he z) (hf z).1

end BanditRLProof.RL.TabularExploration

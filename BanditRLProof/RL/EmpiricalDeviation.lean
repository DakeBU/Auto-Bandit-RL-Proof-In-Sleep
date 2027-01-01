import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
Agarwal et al., June 27, 2026.
Both explicit radii in Proposition A.8, p. 190, fail for 100 fair bits.
-/

open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace BanditRLProof.DiscountedRL

section
def fairBit : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

/-- Product law on the complete length-100 binary sample. -/
def bitSample : Measure (Fin 100 → Bool) := Measure.pi (fun _ => fairBit)

def fraction (ω : Fin 100 → Bool) (b : Bool) : ℝ :=
  (∑ i, if ω i = b then (1:ℝ) else 0) / 100

def deviationTwo (ω : Fin 100 → Bool) :=
  Real.sqrt (∑ b, (fraction ω b - 1/2)^2)

def deviationOne (ω : Fin 100 → Bool) :=
  ∑ b, |fraction ω b - 1/2|

def bitRisk : ℝ := (1/2:ℝ)^101

/-- The stated Euclidean radius at risk two to the power minus 101. -/
def bitRadius : ℝ :=
  1 / Real.sqrt 100 + Real.sqrt (Real.log (1 / bitRisk) / (2 * 100))
end

section
instance fair_prob : IsProbabilityMeasure fairBit := by unfold fairBit; infer_instance
instance sample_prob : IsProbabilityMeasure bitSample := by unfold bitSample; infer_instance

theorem fair_mass (b : Bool) : fairBit.real {b} = 1/2 := by
  rw [Measure.real,fairBit,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply]
  norm_num

theorem radius_lt : bitRadius < 7/10 := by
  have he : 1 / bitRisk = (2:ℝ)^101 := by
    rw [bitRisk,one_div,← inv_pow]
    norm_num
  rw [bitRadius,he,Real.log_pow,show Real.sqrt 100 = 10 by norm_num]
  have hs : Real.sqrt ((↑(101:ℕ) : ℝ) * Real.log 2 / (2 * 100)) < 3/5 := by
    apply (Real.sqrt_lt' (by norm_num : (0:ℝ) < 3/5)).2
    norm_num
    linarith only [Real.log_two_lt_d9]
  linarith

/-- A failure on the all-true sequence alone costs twice the allowed risk. -/
theorem miss_constant (E : Set (Fin 100 → Bool)) (h : (fun _ => true) ∉ E) :
    bitSample.real E < 1 - bitRisk := by
  let z : Fin 100 → Bool := fun _ => true
  have hp : bitSample.real {z} = (1/2:ℝ)^100 := by
    rw [Measure.real,bitSample,Measure.pi_singleton,ENNReal.toReal_prod]
    change (∏ i, fairBit.real {z i}) = _
    simp [fair_mass]
  have hi : E ⊆ ({z} : Set (Fin 100 → Bool))ᶜ := by
    intro ω hw he
    rw [Set.mem_singleton_iff.mp he] at hw
    exact h hw
  have hc := probReal_add_probReal_compl (μ := bitSample) (measurableSet_singleton z)
  apply lt_of_le_of_lt (measureReal_mono hi)
  rw [hp] at hc
  unfold bitRisk
  linarith only [hc]

/-- Both advertised success probabilities fail for this one discrete distribution. -/
theorem bit_results :
  IsProbabilityMeasure bitSample ∧
  (∀ b, fairBit.real {b} = 1/2) ∧
  iIndepFun (fun i (ω : Fin 100 → Bool) => ω i) bitSample ∧
  (∀ i, bitSample.map (fun ω => ω i) = fairBit) ∧
  0 < bitRisk ∧ bitRisk < 1 ∧
  bitSample.real {ω | deviationTwo ω ≤ bitRadius} < 1 - bitRisk ∧
  bitSample.real {ω | deviationOne ω ≤ Real.sqrt 2 * bitRadius} < 1 - bitRisk := by
  refine ⟨sample_prob,fair_mass,?_,?_,by norm_num [bitRisk],by norm_num [bitRisk],?_,?_⟩
  · exact iIndepFun_pi (μ := fun _ : Fin 100 => fairBit) (X := fun _ => id)
      (fun _ => aemeasurable_id)
  · intro i
    exact (measurePreserving_eval (fun _ : Fin 100 => fairBit) i).map_eq
  · apply miss_constant
    change ¬ (deviationTwo (fun _ => true) ≤ bitRadius)
    apply not_le.mpr
    refine radius_lt.trans ?_
    norm_num [deviationTwo,fraction,Fintype.sum_bool]
    have hlt : Real.sqrt 2 < 10/7 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    rw [← one_div, lt_div_iff₀ (by positivity)]
    linarith
  · apply miss_constant
    change ¬ (deviationOne (fun _ => true) ≤ Real.sqrt 2 * bitRadius)
    apply not_le.mpr
    have hlt : Real.sqrt 2 < 10/7 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left radius_lt.le (Real.sqrt_nonneg _)) ?_
    norm_num [deviationOne,fraction,Fintype.sum_bool]
    linarith
end

end BanditRLProof.DiscountedRL

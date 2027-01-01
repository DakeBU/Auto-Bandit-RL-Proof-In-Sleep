import BanditRLProof.OnlineChooseTail
import Mathlib.Probability.ProbabilityMassFunction.Binomial
import Mathlib.Probability.HasLaw

/-!
Orabona, arXiv 1912.13213v10, Lemma A.17, pp. 297–298. Identify the probability of the inclusive
upper tail for every threshold and every number of trials.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

namespace BanditRL.OnlineBinomial

/-- The fair binomial law on the naturals, pushed forward from its finite support. -/
def fairBinomial (n : ℕ) : Measure ℕ :=
  (PMF.binomial (1/2 : ℝ≥0) (by norm_num) n).toMeasure.map Fin.val

theorem fair_atom (n : ℕ) (i : Fin (n+1)) :
    ((PMF.binomial (1/2:ℝ≥0) (by norm_num) n) i).toReal =
      (1/2:ℝ)^n * (n.choose i:ℝ) := by
  have h : ((1/2:ℝ≥0) : ENNReal) ≤ 1 := ENNReal.coe_le_one_iff.mpr (by norm_num)
  rw [PMF.binomial_apply, ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_sub_of_le h (by simp)]
  norm_num only [ENNReal.coe_toReal,ENNReal.toReal_one,ENNReal.toReal_natCast,
    NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  rw [← pow_add,Fin.val_last,
    Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]

theorem fair_tail_sum :
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℕ) (n k : ℕ), HasLaw X (fairBinomial n) P →
    P.real {ω | k ≤ X ω} = (1/2:ℝ)^n * chooseTail n k := by
  intro Ω _ P _ X n k hx
  let μ := PMF.binomial (1/2:ℝ≥0) (by norm_num) n
  let S := (Fin.val : Fin (n+1) → ℕ) ⁻¹' Set.Ici k
  change (P (X ⁻¹' Set.Ici k)).toReal = _
  rw [← Measure.map_apply_of_aemeasurable hx.aemeasurable measurableSet_Ici,hx.map_eq,
    fairBinomial,Measure.map_apply (by fun_prop) measurableSet_Ici]
  change (μ.toMeasure S).toReal = _
  have hfin (i : Fin (n+1)) : S.indicator μ i ≠ ⊤ := by
    by_cases h : i ∈ S
    · rw [Set.indicator_of_mem h]
      exact μ.apply_ne_top _
    · simp [h]
  rw [PMF.toMeasure_apply_fintype,ENNReal.toReal_sum (fun i _ => hfin i),
    Finset.sum_fin_eq_sum_range,chooseTail,Finset.mul_sum]
  have he : Finset.Icc k n = (Finset.range (n+1)).filter (fun i => k ≤ i) := by
    ext i
    simp [and_comm]
  rw [he,Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have ht := Finset.mem_range.mp hi
  rw [dif_pos ht]
  by_cases h : k ≤ i
  · rw [if_pos h,Set.indicator_of_mem (show (⟨i,ht⟩ : Fin (n+1)) ∈ S from h)]
    exact fair_atom n _
  · rw [if_neg h,Set.indicator_of_notMem (show (⟨i,ht⟩ : Fin (n+1)) ∉ S from h)]
    simp

end BanditRL.OnlineBinomial

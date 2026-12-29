import BanditRLProof.OnlineEvenTail
import BanditRLProof.OnlineBinomialPoint
import BanditRLProof.OnlineBinomialLaw

/-!
Orabona, arXiv 1912.13213v10, Lemma A.17, pp. 297–298. Both estimates on the interior and the
second estimate at the right endpoint, where the probability is exact.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.KLUCB
open scoped NNReal

noncomputable section

namespace BanditRL.OnlineBinomial

theorem tail_factors (n k j q : ℝ) (hn : 0 < n) (hj : 0 < j) (hkj : j ≤ k) (hq : 0 ≤ q) :
    Real.sqrt (n/(k*j)) * k = Real.sqrt (n*(k/j)) ∧
      1/(2*q/Real.sqrt n+1) ≤ 1/(2*q+Real.sqrt n) * Real.sqrt (n*(k/j)) := by
  have hk := hj.trans_le hkj
  constructor
  · calc
      _ = Real.sqrt (n/(k*j)) * Real.sqrt (k^2) := by rw [Real.sqrt_sq hk.le]
      _ = _ := by rw [← Real.sqrt_mul (by positivity)];congr 1;field_simp
  · have hs : Real.sqrt n ≤ Real.sqrt (n*(k/j)) :=
      Real.sqrt_le_sqrt (le_mul_of_one_le_right hn.le ((one_le_div hj).mpr hkj))
    calc
      _ = 1/(2*q+Real.sqrt n) * Real.sqrt n := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)

theorem fair_interior :
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℕ) (m q : ℕ), 1 ≤ m → q < m → HasLaw X (fairBinomial (2*m)) P →
    let n : ℝ := 2*(m:ℝ)
    let t := Real.exp (-n * bernoulliKLCore (1/2+(q:ℝ)/n) (1/2))
    let a := (1/3:ℝ) * (1/(2*(q:ℝ)+Real.sqrt n)) *
      Real.sqrt (n * (((m:ℝ)+q)/((m:ℝ)-q))) * t
    let b := (1/3:ℝ) * (1/(2*(q:ℝ)/Real.sqrt n+1)) * t
    a ≤ P.real {ω | m+q ≤ X ω} ∧ b ≤ a := by
  intro Ω _ P _ X m q hm hq hlaw n t a b
  let k : ℝ := (m:ℝ)+q
  let j : ℝ := (m:ℝ)-q
  have hn : 0 < n := by unfold n;positivity
  have hj : 0 < j := sub_pos.mpr (by exact_mod_cast hq)
  have hkj : j ≤ k := by unfold j k;linarith [Nat.cast_nonneg (α := ℝ) q]
  have hk := hj.trans_le hkj
  obtain ⟨hf,hg⟩ := tail_factors n k j q hn hj hkj (Nat.cast_nonneg q)
  have ht : 0 < t := Real.exp_pos _
  constructor
  · have hmass := (coefficient_lower (2*m) (m+q) (by omega) (by omega)).2
    have hsum := even_tail m q hm hq.le
    have htail := hsum.2.2.2.1.trans hsum.2.2.1
    have hcn : ((2*m:ℕ):ℝ) = n := by unfold n;push_cast;rfl
    have hck : ((m+q:ℕ):ℝ) = k := by unfold k;push_cast;rfl
    have hp : k/n = 1/2+(q:ℝ)/n := by
      field_simp
      unfold k n
      ring
    have hc : n-k=j := by unfold n k j;ring
    rw [hcn,hck,hp,hc] at hmass
    rw [hcn,hck] at htail
    rw [fair_tail_sum P X _ _ hlaw]
    calc
      a = (1/3 * t * Real.sqrt (n/(k*j))) * (k/(2*q+Real.sqrt n)) := by
        change 1/3 * (1/(2*q+Real.sqrt n)) * Real.sqrt (n*(k/j)) * t = _
        rw [← hf]
        ring
      _ ≤ ((1/2:ℝ)^(2*m) * ((2*m).choose (m+q):ℝ)) * (k/(2*q+Real.sqrt n)) :=
        mul_le_mul_of_nonneg_right hmass.le (by positivity)
      _ ≤ _ := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left htail (by positivity)
  · have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg
      (by norm_num : (0:ℝ) ≤ 1/3)) ht.le
    change _ ≤ 1/3 * (1/(2*q+Real.sqrt n)) * Real.sqrt (n*(k/j)) * t
    rw [mul_assoc (1/3:ℝ) (1/(2*q+Real.sqrt n))]
    exact h

theorem fair_top :
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℕ) (m : ℕ), 1 ≤ m → HasLaw X (fairBinomial (2*m)) P →
    let n : ℝ := 2*(m:ℝ)
    let t := Real.exp (-n * bernoulliKLCore (1/2+(m:ℝ)/n) (1/2))
    P.real {ω | 2*m ≤ X ω} = (1/2:ℝ)^(2*m) ∧ t = (1/2:ℝ)^(2*m) ∧
    (1/3:ℝ) * (1/(2*(m:ℝ)/Real.sqrt n+1)) * t < P.real {ω | 2*m ≤ X ω} := by
  intro Ω _ P _ X m hm hlaw n t
  have hm' : 0 < (m:ℝ) := by positivity
  have hprob : P.real {ω | 2*m ≤ X ω} = (1/2:ℝ)^(2*m) := by
    rw [fair_tail_sum P X _ _ hlaw]
    simp [chooseTail]
  have ht : t = (1/2:ℝ)^(2*m) := by
    have he : 1/2 + (m:ℝ)/n = 1 := by unfold n;field_simp;norm_num
    unfold t
    rw [he,← entropy_top]
    unfold n
    push_cast
    rfl
  refine ⟨hprob,ht,?_⟩
  rw [← show t = P.real {ω | 2*m ≤ X ω} from ht.trans hprob.symm]
  have hs : 0 ≤ 2*(m:ℝ)/Real.sqrt n := by positivity
  have hu : 1/(2*(m:ℝ)/Real.sqrt n + 1) ≤ 1 :=
    (div_le_one (by linarith)).mpr (by linarith)
  exact mul_lt_of_lt_one_left (show 0 < t from Real.exp_pos _) (by linarith)

end BanditRL.OnlineBinomial

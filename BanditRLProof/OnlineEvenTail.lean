import BanditRLProof.OnlineChooseTail

/-!
Orabona, arXiv 1912.13213v10, Remark A.16 and the coefficient step in A.17, pp. 297–298. Both endpoints
are included. The simplified central bound improves on one term only for n > 4.
-/

noncomputable section

namespace BanditRL.OnlineBinomial

theorem offset_denom (n q : ℝ) (hn : 0 < n) (hq : 0 ≤ q) :
    tailDenom (n/2+q) n = q + Real.sqrt (q^2+n+1) - 1 ∧
    q + Real.sqrt (q^2+n+1) - 1 ≤ 2*q + Real.sqrt n := by
  constructor
  · rw [denominator_form,add_sub_cancel_left]
  · have h : Real.sqrt (q^2+n+1) ≤ q + Real.sqrt n + 1 := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      nlinarith [Real.sq_sqrt hn.le,Real.sqrt_nonneg n,mul_nonneg hq (Real.sqrt_nonneg n)]
    linarith

theorem even_tail :
  ∀ m q : ℕ, 1 ≤ m → q ≤ m →
    let n := 2*m
    let k := m+q
    let D := (q:ℝ) + Real.sqrt ((q:ℝ)^2+n+1) - 1
    0 < D ∧ D = tailDenom k n ∧
    (n.choose k : ℝ) * ((k:ℝ)/D) ≤ chooseTail n k ∧
    (n.choose k : ℝ) * ((k:ℝ)/(2*(q:ℝ)+Real.sqrt n)) ≤ (n.choose k : ℝ) * ((k:ℝ)/D) ∧
    (q=m → (n.choose k : ℝ) * ((k:ℝ)/D) = chooseTail n k) := by
  intro m q hm hq n k D
  have hn : 1 ≤ n := by unfold n;omega
  have hk : k ≤ n := by unfold n k;omega
  have hm' : n ≤ 2*k := by unfold n k;omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hk' : (k:ℝ) = (n:ℝ)/2 + q := by unfold k n;push_cast;ring
  obtain ⟨he,hu⟩ := offset_denom n q hn' (Nat.cast_nonneg _)
  have hd : D = tailDenom k n := by rw [hk'];exact he.symm
  have hp : 0 < D := by
    rw [hd,hk']
    exact denominator_pos _ _ hn' (by simp)
  refine ⟨hp,hd,?_,?_,?_⟩
  · rw [hd]
    exact choose_upper_tail n k hn hm' hk
  · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hp hu)
      (by positivity)
  · intro h
    have ht : k = n := by unfold n k;omega
    rw [hd,ht,denominator_top n hn'.le,div_self hn'.ne']
    simp [chooseTail]

theorem center_factor (n : ℝ) (hn : 0 < n) :
    (n/2) / (Real.sqrt (n+1) - 1) = (Real.sqrt (n+1)+1)/2 ∧
    1 < (Real.sqrt (n+1)+1)/2 := by
  have h : 1 < Real.sqrt (n+1) := (Real.lt_sqrt (by norm_num)).mpr (by linarith)
  constructor
  · rw [div_eq_iff (by linarith : Real.sqrt (n+1)-1 ≠ 0)]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ n+1)]
  · linarith

theorem central_tail :
  ∀ m : ℕ, 1 ≤ m →
    let n := 2*m
    let C := (n.choose m : ℝ)
    let R := C * ((m:ℝ)/(Real.sqrt ((n:ℝ)+1)-1))
    R ≤ chooseTail n m ∧ C * ((m:ℝ)/Real.sqrt n) ≤ R ∧
    C * ((m:ℝ)/Real.sqrt n) = C * (Real.sqrt n/2) ∧
    (C < C * (Real.sqrt n/2) ↔ 4 < n) := by
  intro m hm n C R
  have hn : 0 < (n:ℝ) := by unfold n;positivity
  have hc : 0 < C := by
    unfold C
    exact_mod_cast Nat.choose_pos (show m ≤ n by unfold n;omega)
  have h := even_tail m 0 hm (Nat.zero_le _)
  obtain ⟨_,_,hl,hu,_⟩ := h
  simp only [Nat.add_zero,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_add,
    mul_zero] at hl hu
  refine ⟨hl,hu,?_,?_⟩
  · congr 1
    rw [div_eq_div_iff (Real.sqrt_pos.mpr hn).ne' (by norm_num),← sq,Real.sq_sqrt hn.le]
    unfold n
    push_cast
    ring
  · rw [lt_mul_iff_one_lt_right hc,lt_div_iff₀ (by norm_num : (0:ℝ) < 2),one_mul,
      Real.lt_sqrt (by norm_num)]
    norm_num

end BanditRL.OnlineBinomial

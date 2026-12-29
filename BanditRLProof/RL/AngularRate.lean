import BanditRLProof.RL.AngularMoments

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 5, auxiliary analysis for Theorem 5.5, pp. 67–68.
Derive a dimension-dependent lower bound from three explicit sequences of moment inequalities.
-/

open Finset
noncomputable section
namespace BanditRLProof.RL.AngularLower

theorem alignment_cost (m b r A J R : ℝ) (hm : 0 < m)
    (ha : A ≤ 4*m*r) (hj : 3*m*J ≤ 4*R)
    (hy : 2*b*m*(m-2*m*r) ≤ b^2*A + m^2*J) :
    3*b*m ≤ 6*b*m*r + 6*b^2*r + 2*R := by
  apply le_of_mul_le_mul_left _ hm
  linarith only [hy, mul_le_mul_of_nonneg_left ha (sq_nonneg b),mul_le_mul_of_nonneg_left hj hm.le]

theorem angular_budget (m : ℝ) (n : ℕ) (hm : 0 < m)
    (r A J : ℕ → ℝ) (hr : ∀ i < n, 0 ≤ r i)
    (ha : ∀ i < n, A i ≤ 4*m*r i) (hj : J 0 = 0)
    (hs : ∀ i < n, 3*m*(J (i+1)-J i) ≤ 4*r i)
    (hy : ∀ i < n, 2*Real.sqrt n*m*(m-2*m*r i) ≤ (n:ℝ)*A i + m^2*J i) :
    3*Real.sqrt n*m*n ≤ (6*Real.sqrt n*m + 8*n)*(∑ i ∈ range n, r i) := by
  have hn : Real.sqrt (n:ℝ) ^ 2 = n := Real.sq_sqrt (by positivity)
  let R := ∑ j ∈ range n, r j
  have step (i : ℕ) (hi : i ∈ range n) :
      3*Real.sqrt n*m ≤ (6*Real.sqrt n*m+6*n)*r i + 2*R := by
    have h := mem_range.mp hi
    have he := energy_prefix m i r J hj fun j hji => hs j (lt_trans hji h)
    have hsub : ∑ j ∈ range i, r j ≤ R :=
      sum_le_sum_of_subset_of_nonneg (range_mono h.le) fun j hj _ => hr j (mem_range.mp hj)
    have bound := alignment_cost m (Real.sqrt n) (r i) (A i) (J i) R hm (ha i h)
      (he.trans (by gcongr)) (by rw [hn]; exact hy i h)
    rw [hn] at bound
    linarith only [bound]
  have total := sum_le_sum step
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib,← mul_sum,
    sum_const,card_range,nsmul_eq_mul] at total
  dsimp [R] at total
  linarith only [total]

theorem angular_rate (d n : ℕ) (m : ℝ) (hd : 2 ≤ d) (hn : 1 ≤ n) (ht : (d:ℝ)^2 ≤ 16*n)
    (hm : m = ((d/2:ℕ) : ℝ))
    (r A J : ℕ → ℝ) (hr : ∀ i < n, 0 ≤ r i)
    (ha : ∀ i < n, A i ≤ 4*m*r i) (hj : J 0 = 0)
    (hs : ∀ i < n, 3*m*(J (i+1)-J i) ≤ 4*r i)
    (hy : ∀ i < n, 2*Real.sqrt n*m*(m-2*m*r i) ≤ (n:ℝ)*A i + m^2*J i) :
    (d:ℝ)*Real.sqrt n/20 ≤ ∑ i ∈ range n, r i := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmp : 0 < m := by rw [hm]; exact_mod_cast (show 0 < d/2 by omega)
  have hd₁ : (d:ℝ) ≤ 3*m := by rw [hm]; exact_mod_cast (show d ≤ 3*(d/2) by omega)
  have hd₂ : 2*m ≤ (d:ℝ) := by rw [hm]; exact_mod_cast (show 2*(d/2) ≤ d by omega)
  have hb := Real.sqrt_nonneg (n:ℝ)
  have hsq := Real.sq_sqrt hp.le
  have hd₃ : (d:ℝ) ≤ 4*Real.sqrt n := by nlinarith
  have hcap : 6*Real.sqrt n*m+8*n ≤ 20*(n:ℝ) := by
    nlinarith only [hsq,mul_le_mul_of_nonneg_left (hd₂.trans hd₃) hb]
  have hpos : 0 ≤ ∑ i ∈ range n, r i := sum_nonneg fun i hi => hr i (mem_range.mp hi)
  have hbgt := angular_budget m n hmp r A J hr ha hj hs hy
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_right hd₁ (mul_nonneg hb hp.le),
    hbgt.trans (mul_le_mul_of_nonneg_right hcap hpos)]

end BanditRLProof.RL.AngularLower

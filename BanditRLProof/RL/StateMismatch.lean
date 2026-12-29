import BanditRLProof.RL.BarrierCoverage

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–123.
Represent the finite mismatch coefficient as the maximum absolute ratio under coverage. Weight action-wise advantage bounds by a comparator occupancy and sum over states.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

def stateMismatch {S : Type*} [Fintype S] [Nonempty S] (m d : S → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun s => |d s / m s|)

theorem finite_mismatch {S : Type*} [Fintype S] [Nonempty S]
    (m d : S → ℝ) (hm : ∀ u, 0 ≤ m u) (hd : ∀ u, 0 ≤ d u)
    (hcover : ∀ u, m u = 0 → d u = 0) (c : ℝ) (hpos : 0 ≤ c) :
    stateMismatch m d ≤ c ↔ ∀ u, d u ≤ c * m u := by
  simp only [stateMismatch, Finset.sup'_le_iff, Finset.mem_univ, forall_const]
  apply forall_congr'
  intro u
  rw [abs_of_nonneg (div_nonneg (hd u) (hm u))]
  rcases (hm u).eq_or_lt with h | h
  · rw [← h,hcover u h.symm,div_zero,mul_zero]
    simp [hpos]
  · exact div_le_iff₀ h

theorem weighted_advantage {S A : Type*} [Fintype S] [Fintype A] [Nonempty S]
    (m : S → ℝ) (hm : ∀ s, 0 ≤ m s)
    (d : S × A → ℝ) (hd : ∀ x, 0 ≤ d x)
    (hc : ∀ u, m u = 0 → visits d u = 0)
    (B : S × A → ℝ) (κ : ℝ) (hk : 0 ≤ κ)
    (hb : ∀ s a, m s * B (s,a) ≤ 2 * κ / (Fintype.card S : ℝ)) :
    ∑ x, d x * B x ≤ 2 * κ * stateMismatch m (visits d) := by
  let M := stateMismatch m (visits d)
  have hv (u : S) : 0 ≤ visits d u := Finset.sum_nonneg fun a _ => hd (u,a)
  have hM : 0 ≤ M := by
    let u : S := Classical.arbitrary S
    exact (abs_nonneg _).trans
      (Finset.le_sup' (fun s => |visits d s / m s|) (mem_univ u))
  have hmj := (finite_mismatch m (visits d) hm hv hc M hM).mp le_rfl
  have hn : 0 < (Fintype.card S : ℝ) := by positivity
  let c := 2 * κ / (Fintype.card S : ℝ)
  have hc0 : 0 ≤ c := by unfold c; positivity
  have row (s : S) : ∑ a, d (s,a)*B (s,a) ≤ M*c := by
    by_cases h : m s = 0
    · have hz : ∀ a, d (s,a) = 0 := by
        intro a
        have he := Finset.single_le_sum (f := fun a => d (s,a)) (fun a _ => hd _) (mem_univ a)
        exact le_antisymm (he.trans_eq (hc s h)) (hd _)
      simpa only [hz,zero_mul,Finset.sum_const_zero] using mul_nonneg hM hc0
    · apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (hm s) (Ne.symm h))
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ a, d (s,a)*c := by
          apply Finset.sum_le_sum
          intro a _
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (hb s a) (hd _)
        _ = visits d s * c := by rw [visits,Finset.sum_mul]
        _ ≤ M*m s*c := mul_le_mul_of_nonneg_right (hmj s) hc0
        _ = m s*(M*c) := by ring
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_le_sum (fun s _ => row s)).trans_eq ?_
  rw [Finset.sum_const,card_univ,nsmul_eq_mul]
  change (Fintype.card S : ℝ) * (M * (2 * κ / (Fintype.card S : ℝ))) = 2 * κ * M
  field_simp

end BanditRLProof.PolicyGradient

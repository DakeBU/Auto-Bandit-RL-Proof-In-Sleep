import BanditRLProof.RL.AscentReciprocal

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, p. 121.
Derived comparison principles for bounding all reciprocal weights and their common normalizer.
-/

open Filter Topology Finset
open BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem bounded_row_denominators {A : Type*} [Fintype A] [Nonempty A]
    (z : ℕ → A → ℝ) (N : ℕ)
    (hsum : ∀ t ≥ N, ∑ a, z t a = ∑ a, z N a)
    (hbound : ∀ a, ∃ R : ℝ, ∀ t ≥ N, Real.exp (-z t a) ≤ R) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ≥ N, softmaxDenominator (z t) ≤ B := by
  choose R hR using hbound
  let K := ∑ a, (z N a + R a)
  let y := fun a => K - R a
  refine ⟨softmaxDenominator y,softmaxDenominator_pos y,?_⟩
  intro t ht
  have nn (a : A) : 0 ≤ z t a + R a := by
    linarith [Real.add_one_le_exp (-z t a), hR a t ht]
  have hK : ∑ a, (z t a + R a) = K := by
    unfold K
    rw [sum_add_distrib, hsum t ht, sum_add_distrib]
  apply sum_le_sum
  intro a _
  apply Real.exp_le_exp.mpr
  have ha := single_le_sum (f := fun j => z t j + R j) (fun j _ => nn j) (mem_univ a)
  exact le_sub_iff_add_le.mpr (ha.trans_eq hK)

theorem row_barrier_bound (f g D : ℕ → ℝ) (N : ℕ) (p q : ℝ) (hp : 0 < p) (hq : 0 ≤ q)
    (hf : ∀ t ≥ N, 0 ≤ f t)
    (hdrop : ∀ t ≥ N, p / D t ≤ f t - f (t+1))
    (hrise : ∀ t ≥ N, g (t+1) - g t ≤ q / D t) :
    ∀ t ≥ N, g t ≤ g N + q / p * f N := by
  have hratio := div_nonneg hq hp.le
  have h (t : ℕ) (ht : t ≥ N) : g t + q / p * f t ≤ g N + q / p * f N := by
    induction t,ht using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have he : q / D n = q / p * (p / D n) := by
        rw [← mul_div_assoc, div_mul_cancel₀ _ hp.ne']
      have hd := mul_le_mul_of_nonneg_left (hdrop n hn) hratio
      linarith only [ih,(hrise n hn).trans (he.trans_le hd)]
  intro t ht
  exact (le_add_of_nonneg_right (mul_nonneg hratio (hf t ht))).trans (h t ht)

end BanditRLProof.PolicyGradient

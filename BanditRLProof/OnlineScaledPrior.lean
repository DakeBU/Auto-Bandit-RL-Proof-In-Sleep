import BanditRLProof.OnlineScaledRegret
import Mathlib.Tactic

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, p. 88.
Construct the prior at any minimum scale and bound its weighted cost.
-/

open Finset BanditRL.OnlineGamma BanditRL.OnlineBregman

noncomputable section

namespace BanditRL.OnlineEntropy

def scaleSeed {d : ℕ} (c : Fin d → ℝ) (m i : Fin d) : ℝ :=
  c m / (∑ k, c k) + if i = m then 1 - (∑ _k : Fin d, c m / (∑ k, c k)) else 0

theorem scale_seed_valid {d : ℕ} {c : Fin d → ℝ} (m : Fin d)
    (hc : ∀ i, 0 < c i) (hm : ∀ i, c m ≤ c i) :
    scaleSeed c m ∈ nonnegativeMassSimplex d 1 ∧
    (∀ i, 0 < c m / (∑ k, c k) ∧ c m / (∑ k, c k) ≤ scaleSeed c m i) ∧
    1 ≤ (∑ k, c k) / c m := by
  have hu : c m ≤ ∑ i, c i :=
    single_le_sum (f:=c) (fun i _ => (hc i).le) (mem_univ m)
  have hC := lt_of_lt_of_le (hc m) hu
  let b := c m / (∑ k, c k)
  have hb : 0 < b := div_pos (hc m) hC
  have hl : (∑ _i : Fin d, b) ≤ 1 := by
    unfold b
    rw [← sum_div]
    exact (div_le_one hC).mpr (sum_le_sum (fun i _ => hm i))
  have ha (i) : b ≤ scaleSeed c m i := by
    change b ≤ b + if i = m then 1 - (∑ _k : Fin d, b) else 0
    split
    · linarith only [hl]
    · exact (add_zero b).symm.le
  refine ⟨⟨fun i => (hb.trans_le (ha i)).le,?_⟩,fun i => ⟨hb,ha i⟩,(one_le_div (hc m)).mpr hu⟩
  simp [scaleSeed,sum_add_distrib]

theorem scale_seed_prior {d : ℕ} {c : Fin d → ℝ} (m : Fin d)
    (hc : ∀ i, 0 < c i) (hm : ∀ i, c m ≤ c i) :
    (∀ i, i ≠ m → scaleSeed c m i = c m / c i * (c i / (∑ k, c k))) ∧
    scaleSeed c m m = 1 - ∑ i ∈ univ.erase m, scaleSeed c m i := by
  have he := (scale_seed_valid m hc hm).1.2
  constructor
  · intro i hi
    simp only [scaleSeed,if_neg hi,add_zero]
    rw [← mul_div_assoc,div_mul_cancel₀ _ (hc i).ne']
  · have h := sum_erase_add univ (scaleSeed c m) (mem_univ m)
    linarith only [he,h]

theorem scale_seed_cost {d : ℕ} {c : Fin d → ℝ} (m : Fin d)
    (hc : ∀ i, 0 < c i) (hm : ∀ i, c m ≤ c i) :
    (∑ i, c i * scaleSeed c m i) ≤ 2 * c m := by
  let b := c m / (∑ i, c i)
  let r := 1 - ∑ _i : Fin d, b
  have hx : (∑ i, c i * scaleSeed c m i) = (∑ i, c i) * b + c m * r := by
    simp [scaleSeed,mul_add, sum_add_distrib, mul_ite, sum_mul, b, r]
  have hC : 0 < ∑ i, c i :=
    (hc m).trans_le (single_le_sum (f:=c) (fun i _ => (hc i).le) (mem_univ m))
  have hb : 0 < b := ((scale_seed_valid m hc hm).2.1 m).1
  have hr : r ≤ 1 := sub_le_self _ (sum_nonneg (fun _ _ => hb.le))
  rw [hx,show (∑ i, c i) * b = c m from mul_div_cancel₀ _ hC.ne']
  nlinarith only [hr,hc m]

end BanditRL.OnlineEntropy

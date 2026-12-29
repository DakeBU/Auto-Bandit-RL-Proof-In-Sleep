import BanditRLProof.OnlineBinaryBets
import BanditRLProof.OnlineFairEntropy
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Remark 5.6, pp. 55–56.
Translate the sequence and every legal fraction to unit scale.
-/

open Finset BanditRL.OnlineBinomial BanditRLProof.KLUCB
noncomputable section
namespace BanditRL.OnlineKT

theorem rescale_signs (c : ℕ → ℝ) (T : ℕ) (L : ℝ) (hL : 0 < L)
    (hc : ∀ i < T, c i = -L ∨ c i = L) :
    ∀ i < T, c i/L = 1 ∨ c i/L = -1 := by
  intro i hi
  rcases hc i hi with e | e
  · exact Or.inr (by rw [e,neg_div,div_self hL.ne'])
  · exact Or.inl (by rw [e,div_self hL.ne'])

theorem rescale_prefix (c : ℕ → ℝ) (T : ℕ) (L : ℝ) :
    ktPrefix (fun i => c i/L) T = ktPrefix c T / L := by
  rw [ktPrefix,ktPrefix,Finset.sum_div]

theorem rescale_factor (c : ℕ → ℝ) (T : ℕ) (L : ℝ) (hL : 0 < L) (β : ℝ) :
    fixedFactor c T β = fixedFactor (fun i => c i/L) T (β*L) := by
  unfold fixedFactor
  refine Finset.prod_congr rfl fun i _ => ?_
  field_simp

theorem rescale_range (L β : ℝ) (hL : 0 < L) :
    β ∈ Set.Icc (-1/L) (1/L) ↔ β*L ∈ Set.Icc (-1:ℝ) 1 := by
  rw [Set.mem_Icc,Set.mem_Icc,div_le_iff₀ hL,le_div_iff₀ hL]

theorem binary_prefix_eq_count (c : ℕ → ℝ) (T : ℕ) (L : ℝ)
    (hc : ∀ i < T, c i = -L ∨ c i = L) :
    let k := ((range T).filter (fun i => c i = L)).card
    ktPrefix c T = L*(2*(k:ℝ)-T) := by
  have eq : ktPrefix c T =
      ∑ i ∈ range T, ((if c i = L then 2*L else 0) - L) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    split_ifs with e
    · rw [e]
      ring
    · rw [(hc i (mem_range.mp hi)).resolve_right e]
      ring
  rw [eq,sum_sub_distrib,← sum_filter,sum_const,sum_const,card_range]
  simp only [nsmul_eq_mul]
  ring

end BanditRL.OnlineKT

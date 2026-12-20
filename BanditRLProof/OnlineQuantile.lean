import BanditRLProof.OnlineLearningRegret
import BanditRLProof.OnlineEntropyKLBoundary
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Analysis.Convex.Basic

/-!
Orabona, v10, printed p. 218, Remark 13.13. Transfer a comparator
bound for the uniform prior to a quantile of the cumulative losses.
Ranks start at zero in Lean. All choices among ties are allowed.
-/

open Finset BanditRL.OnlineLearning BanditRL.OnlineEntropy.KLBoundary
noncomputable section
namespace BanditRL.OnlineExperts
variable {d : ℕ} (g p : ℕ → Fin d → ℝ) (T : ℕ)

def expertLoss (t : ℕ) (u : Fin d → ℝ) : ℝ := ∑ i, g t i * u i

def totalLoss (i : Fin d) : ℝ := ∑ t ∈ range T, g t i

def prefixSet (σ : Equiv.Perm (Fin d)) (j : Fin d) : Finset (Fin d) :=
  (Iic j).map σ.toEmbedding

def prefixLaw (σ : Equiv.Perm (Fin d)) (j i : Fin d) : ℝ :=
  if i ∈ prefixSet σ j then 1 / ((j.val:ℝ)+1) else 0

def uniformLaw (d : ℕ) (_ : Fin d) : ℝ := 1 / (d:ℝ)

def rankRegret (σ : Equiv.Perm (Fin d)) (j : Fin d) : ℝ :=
  (∑ t ∈ range T, expertLoss g t (p t)) - totalLoss g T (σ j)

/-- The ceiling selects a valid one-based rank even at both endpoints. -/
theorem valid_rank (hd : 2 ≤ d) {ε : ℝ} (he : 1 / (d:ℝ) ≤ ε) (hu : ε ≤ 1) :
    ∃ j : Fin d, j.val + 1 = ⌈ε * (d:ℝ)⌉₊ := by
  have h : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hl : 0 < ε := lt_of_lt_of_le (one_div_pos.mpr h) he
  have a : 0 < ⌈ε * (d:ℝ)⌉₊ := Nat.ceil_pos.mpr (mul_pos hl h)
  have b : ⌈ε * (d:ℝ)⌉₊ ≤ d := Nat.ceil_le.mpr (by nlinarith)
  exact ⟨⟨⌈ε * (d:ℝ)⌉₊ - 1,by omega⟩,Nat.sub_add_cancel a⟩

theorem uniform_mem (hd : 2 ≤ d) : uniformLaw d ∈ stdSimplex ℝ (Fin d) := by
  have h : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  exact ⟨fun _ => (one_div_pos.mpr h).le,by simp [uniformLaw,h.ne']⟩

theorem prefix_mem (σ : Equiv.Perm (Fin d)) (j : Fin d) :
    prefixLaw σ j ∈ stdSimplex ℝ (Fin d) := by
  constructor
  · intro i
    unfold prefixLaw
    split <;> positivity
  · have h : (prefixSet σ j).card = j.val + 1 := by
      rw [prefixSet,card_map,Fin.card_Iic]
    have hp : 0 < (j.val:ℝ)+1 := by positivity
    simp [prefixLaw,h,hp.ne']

/-- Only the first j+1 entries of the permutation carry weight. -/
theorem prefix_KL (σ : Equiv.Perm (Fin d)) (j : Fin d) :
    finiteKL (prefixLaw σ j) (uniformLaw d) = Real.log ((d:ℝ) / ((j.val:ℝ)+1)) := by
  have h (i : Fin d) :
      prefixLaw σ j i * Real.log (prefixLaw σ j i / uniformLaw d i) =
      prefixLaw σ j i * Real.log ((d:ℝ) / ((j.val:ℝ)+1)) := by
    unfold prefixLaw uniformLaw
    split
    · simp only [div_eq_mul_inv,one_mul,inv_inv]
      rw [mul_comm ((↑j.val + 1 : ℝ)⁻¹) (d:ℝ)]
    · simp
  simp only [finiteKL,h,← Finset.sum_mul,(prefix_mem σ j).2,one_mul]

/-- The average loss of the leading experts is at most the cutoff loss. -/
theorem prefix_comparison (σ : Equiv.Perm (Fin d)) (hs : Monotone (totalLoss g T ∘ σ))
    (j : Fin d) : rankRegret g p T σ j ≤ comparatorRegret (expertLoss g) p (prefixLaw σ j) T := by
  unfold rankRegret comparatorRegret
  apply sub_le_sub_left
  have hh : (∑ t ∈ range T, expertLoss g t (prefixLaw σ j)) =
      ∑ i, totalLoss g T i * prefixLaw σ j i := by
    simp only [expertLoss,totalLoss,Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hh]
  calc
    _ ≤ ∑ i, totalLoss g T (σ j) * prefixLaw σ j i := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ prefixSet σ j
      · apply mul_le_mul_of_nonneg_right _ ((prefix_mem σ j).1 i)
        obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
        exact hs (mem_Iic.mp ha)
      · simp [prefixLaw,hi]
    _ = _ := by rw [← Finset.mul_sum,(prefix_mem σ j).2,mul_one]

theorem ceil_log (hd : 2 ≤ d) {ε : ℝ} (he : 1 / (d:ℝ) ≤ ε)
    (j : Fin d) (hj : j.val + 1 = ⌈ε * (d:ℝ)⌉₊) :
    0 ≤ Real.log ((d:ℝ) / ((j.val:ℝ)+1)) ∧
    Real.log ((d:ℝ) / ((j.val:ℝ)+1)) ≤ Real.log (1 / ε) := by
  have h : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hl : 0 < ε := lt_of_lt_of_le (one_div_pos.mpr h) he
  have hp : 0 < (j.val:ℝ)+1 := by positivity
  have h1 : (j.val:ℝ)+1 ≤ (d:ℝ) := by exact_mod_cast j.isLt
  refine ⟨Real.log_nonneg ((one_le_div hp).mpr h1),Real.log_le_log (div_pos h hp) ?_⟩
  rw [div_le_div_iff₀ hp hl,one_mul,mul_comm]
  have h2 := Nat.le_ceil (ε * (d:ℝ))
  rw [← hj,Nat.cast_add,Nat.cast_one] at h2
  exact h2

/-- Only nonnegative arguments of the comparator bound are needed. -/
theorem quantile_transfer (hd : 2 ≤ d)
    (σ : Equiv.Perm (Fin d)) (hs : Monotone (totalLoss g T ∘ σ))
    (F : ℝ → ℝ) (hf : MonotoneOn F (Set.Ici 0))
    (hb : ∀ u ∈ stdSimplex ℝ (Fin d), comparatorRegret (expertLoss g) p u T ≤ F (finiteKL u (uniformLaw d)))
    {ε : ℝ} (he : 1 / (d:ℝ) ≤ ε)
    (j : Fin d) (hj : j.val + 1 = ⌈ε * (d:ℝ)⌉₊) :
    let u := prefixLaw σ j
    rankRegret g p T σ j ≤ comparatorRegret (expertLoss g) p u T ∧
      comparatorRegret (expertLoss g) p u T ≤ F (Real.log ((d:ℝ) / ((j.val:ℝ)+1))) ∧
      F (Real.log ((d:ℝ) / ((j.val:ℝ)+1))) ≤ F (Real.log (1 / ε)) := by
  obtain ⟨h0,h1⟩ := ceil_log hd he j hj
  refine ⟨prefix_comparison g p T σ hs j,?_,hf h0 (h0.trans h1) h1⟩
  rw [← prefix_KL σ j]
  exact hb _ (prefix_mem σ j)

end BanditRL.OnlineExperts

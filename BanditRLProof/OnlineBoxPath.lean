import BanditRLProof.OnlineAdaptiveOSD
import BanditRLProof.OnlineConvexExamples
import BanditRLProof.OnlineLinearization
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Section 4.2.4, pp. 40, 45–48.
One clipped decision per axis. Compute the rate from the prefix through the current observation. A zero entry leaves that coordinate fixed.
-/

open Set Finset BanditRL BanditRL.OnlineConvex BanditRL.OnlineSubgradientPolicy
open scoped InnerProductSpace
noncomputable section
namespace BanditRL.OnlineAdaGrad

def axisRate (a b : ℝ) (r : ℕ → ℝ) (t : ℕ) : ℝ :=
  Real.sqrt 2 * (b-a) / (2 * Real.sqrt (∑ j ∈ range (t+1), (r j)^2))

def boxPath {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (x₁ : EuclideanSpace ℝ ι) (g : ℕ → EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι
  | 0 => x₁
  | t+1 =>
    let x := boxPath a b x₁ g t
    WithLp.toLp 2 fun i => if g t i = 0 then x i else
      max (min (x i - axisRate (a i) (b i) (fun j => g j i) t * g t i) (b i)) (a i)

theorem axis_energy_positive (r : ℕ → ℝ) (t : ℕ) (ht : r t ≠ 0) :
    0 < ∑ j ∈ range (t+1), (r j)^2 := by
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨t,mem_range.mpr (Nat.lt_succ_self _),sq_pos_of_ne_zero ht⟩

theorem algorithm_4_1_step {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (x₁ : EuclideanSpace ℝ ι) (g : ℕ → EuclideanSpace ℝ ι) (t : ℕ) (i : ι) :
    boxPath a b x₁ g (t+1) i =
      if g t i = 0 then boxPath a b x₁ g t i else
        max (min (boxPath a b x₁ g t i -
          axisRate (a i) (b i) (fun j => g j i) t * g t i) (b i)) (a i) := by
  rw [boxPath]

theorem box_path_prefix {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (x₁ : EuclideanSpace ℝ ι) (g g' : ℕ → EuclideanSpace ℝ ι) (t : ℕ) (hp : ∀ j < t, g j = g' j) :
    boxPath a b x₁ g t = boxPath a b x₁ g' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hv := ih (fun j hj => hp j (Nat.lt_succ_of_lt hj))
    ext i
    have hr : axisRate (a i) (b i) (fun j => g j i) t =
        axisRate (a i) (b i) (fun j => g' j i) t := by
      have he : (∑ j ∈ range (t+1), (g j i)^2) = ∑ j ∈ range (t+1), (g' j i)^2 :=
        Finset.sum_congr rfl fun j hj => by rw [hp j (mem_range.mp hj)]
      rw [axisRate,axisRate,he]
    rw [algorithm_4_1_step,algorithm_4_1_step,hv,hr,hp t (Nat.lt_succ_self _)]

theorem box_path_feasible {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (x₁ : EuclideanSpace ℝ ι) (g : ℕ → EuclideanSpace ℝ ι) (hx : ∀ i, x₁ i ∈ Icc (a i) (b i))
    (t : ℕ) (i : ι) :
    boxPath a b x₁ g t i ∈ Icc (a i) (b i) := by
  induction t with
  | zero => exact hx i
  | succ t ih =>
    rw [algorithm_4_1_step]
    split
    · exact ih
    · exact ⟨le_max_right _ _,max_le (min_le_right _ _) ((hx i).1.trans (hx i).2)⟩

end BanditRL.OnlineAdaGrad

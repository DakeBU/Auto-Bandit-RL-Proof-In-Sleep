import BanditRLProof.OnlineBregmanProximal
import BanditRLProof.OnlineEntropyKLBoundary

/-!
Orabona, arXiv 1912.13213v10, Example 6.6, p. 64. Identify the interior, prove strict convexity through the
boundary, transfer the generalized KL identity and exhibit an asymmetric pair.
-/

open BanditRL.OnlineBregman
open BanditRL.OnlineEntropy.KLBoundary (entropy)

noncomputable section

namespace BanditRL.OnlineConvex

theorem nonnegative_interior (d : ℕ) :
    interior {x : Fin d → ℝ | ∀ i, 0 ≤ x i} = {x | ∀ i, 0 < x i} := by
  simpa [Set.pi, Set.mem_Ici, Set.mem_Ioi] using
    (interior_pi_set (A := fun _ : Fin d => ℝ) (s := fun _ => Set.Ici (0:ℝ))
      (Set.finite_univ : (Set.univ : Set (Fin d)).Finite))

theorem entropy_strict (d : ℕ) :
    StrictConvexOn ℝ {x : Fin d → ℝ | ∀ i, 0 ≤ x i} entropy := by
  have hc : Convex ℝ {x : Fin d → ℝ | ∀ i, 0 ≤ x i} := by
    intro x hx y hy a b ha hb _ i
    exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  refine ⟨hc,?_⟩
  intro x hx y hy hne a b ha hb hab
  obtain ⟨j,hj⟩ : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hne (funext h)
  simp only [entropy,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_lt_sum
  · intro i _
    exact Real.strictConvexOn_mul_log.convexOn.2
      (Set.mem_Ici.mpr (hx i)) (Set.mem_Ici.mpr (hy i)) ha.le hb.le hab
  · exact ⟨j,Finset.mem_univ _,Real.strictConvexOn_mul_log.2
      (Set.mem_Ici.mpr (hx j)) (Set.mem_Ici.mpr (hy j)) hj ha hb hab⟩

theorem entropy_asymmetry :
    ∃ x y : Fin 1 → ℝ, (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
      divergence entropy x y ≠ divergence entropy y x := by
  let x : Fin 1 → ℝ := fun _ => 1
  let y : Fin 1 → ℝ := fun _ => Real.exp 2
  have hx (i) : 0 < x i := one_pos
  have hy (i) : 0 < y i := Real.exp_pos _
  refine ⟨x,y,hx,hy,?_⟩
  have h1 := (BanditRL.OnlineEntropy.KLBoundary.generalized_identity x y
    (fun i => (hx i).le) hy).2
  have h2 := (BanditRL.OnlineEntropy.KLBoundary.generalized_identity y x
    (fun i => (hy i).le) hx).2
  unfold BanditRL.OnlineEntropy.KLBoundary.divergence at h1 h2
  unfold divergence
  rw [h1,h2]
  simp [x,y,Real.log_inv]
  linarith

theorem orthant_gap :
  (∀ d : ℕ,
    let X : Set (Fin d → ℝ) := {x | ∀ i, 0 ≤ x i}
    interior X = {x | ∀ i, 0 < x i} ∧
    StrictConvexOn ℝ X entropy ∧ DifferentiableOn ℝ entropy (interior X) ∧
    ∀ x ∈ X, ∀ y ∈ interior X,
      divergence entropy x y = ∑ i, (x i * Real.log (x i / y i) - x i + y i)) ∧
  (∃ x y : Fin 1 → ℝ, (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
    divergence entropy x y ≠ divergence entropy y x) := by
  refine ⟨?_,entropy_asymmetry⟩
  intro d X
  refine ⟨nonnegative_interior d,entropy_strict d,?_,?_⟩
  · intro y hy
    have hp : ∀ i, 0 < y i := (nonnegative_interior d).le hy
    exact (BanditRL.OnlineEntropy.KLBoundary.generalized_identity y y
      (fun i => (hp i).le) hp).1.differentiableWithinAt
  · intro x hx y hy
    exact (BanditRL.OnlineEntropy.KLBoundary.generalized_identity x y hx
      ((nonnegative_interior d).le hy)).2

end BanditRL.OnlineConvex

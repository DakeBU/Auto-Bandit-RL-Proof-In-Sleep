import BanditRLProof.OnlineThresholdMinimum

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, pp. 117–118, with the absolute value subdifferential on p. 18.
Separate the full objective and identify the unique vector update from the earlier subgradients.
-/

open Finset BanditRL.OnlineConvex BanditRL.OnlineRisk

noncomputable section

namespace BanditRL.OnlineLearning.Leader

def l1Objective {d : ℕ} (L α ρ : ℝ) (g : ℕ → Fin d → ℝ) (k : ℕ) (x : Fin d → ℝ) : ℝ :=
  L * Real.sqrt ((k:ℝ)+1) / (2 * α) * (∑ j, x j ^ 2) +
    ρ * ((k:ℝ)+1) * (∑ j, |x j|) + ∑ i ∈ range k, ∑ j, g i j * x j

theorem sparse_separation {d : ℕ} (L α ρ : ℝ) (g : ℕ → Fin d → ℝ)
    (k : ℕ) (x : Fin d → ℝ) :
    l1Objective L α ρ g k x =
    ∑ j, absCost (L * Real.sqrt ((k:ℝ)+1) / α) (ρ * ((k:ℝ)+1))
      (∑ i ∈ range k, g i j) (x j) := by
  unfold l1Objective absCost
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum]
  congr 1
  · ring
  · simp_rw [sum_mul]
    exact sum_comm

theorem sparse_thresholds {d : ℕ} {L α ρ : ℝ} (hL : 0 < L) (hα : 0 < α) (hρ : 0 ≤ ρ)
    (g : ℕ → Fin d → ℝ) (k : ℕ) (x : Fin d → ℝ) :
    (∀ y, l1Objective L α ρ g k x ≤ l1Objective L α ρ g k y) ↔
      ∀ j, x j = softThreshold (L * Real.sqrt ((k:ℝ)+1) / α)
        (ρ * ((k:ℝ)+1)) (∑ i ∈ range k, g i j) := by
  let a := L * Real.sqrt ((k:ℝ)+1) / α
  let b := ρ * ((k:ℝ)+1)
  let θ := fun j => ∑ i ∈ range k, g i j
  let z := fun j => softThreshold a b (θ j)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hz (j : Fin d) : ∀ u, absCost a b (θ j) (z j) ≤ absCost a b (θ j) u :=
    (threshold_characterization ha hb (θ j) (z j)).mpr rfl
  simp_rw [sparse_separation]
  constructor
  · intro hx j
    by_contra hn
    have bad : ¬ ∀ u, absCost a b (θ j) (x j) ≤ absCost a b (θ j) u :=
      mt (threshold_characterization ha hb (θ j) (x j)).mp hn
    push Not at bad
    obtain ⟨u,hu⟩ := bad
    apply not_lt_of_ge (hx z)
    exact sum_lt_sum (fun i _ => hz i (x i)) ⟨j,mem_univ _,(hz j u).trans_lt hu⟩
  · intro hx y
    exact sum_le_sum fun j _ =>
      (threshold_characterization ha hb (θ j) (x j)).mpr (hx j) (y j)

theorem example_7_24 {d : ℕ} {L α ρ : ℝ} (hL : 0 < L) (hα : 0 < α) (hρ : 0 ≤ ρ)
    (g : ℕ → Fin d → ℝ) (k : ℕ) :
    let θ := fun j => ∑ i ∈ range k, g i j
    let x := fun j => -α * Real.sign (θ j) *
      max (|θ j| - ρ * ((k:ℝ)+1)) 0 / (L * Real.sqrt ((k:ℝ)+1))
    (∀ y, l1Objective L α ρ g k x ≤ l1Objective L α ρ g k y) ∧
      ∀ u, (∀ y, l1Objective L α ρ g k u ≤ l1Objective L α ρ g k y) → u = x := by
  intro θ x
  have hx (j : Fin d) : x j = softThreshold (L * Real.sqrt ((k:ℝ)+1) / α)
      (ρ * ((k:ℝ)+1)) (θ j) := by
    unfold x softThreshold
    rw [div_div_eq_mul_div]
    ring
  refine ⟨(sparse_thresholds hL hα hρ g k x).mpr hx, ?_⟩
  intro u hu
  funext j
  exact ((sparse_thresholds hL hα hρ g k u).mp hu j).trans (hx j).symm

end BanditRL.OnlineLearning.Leader

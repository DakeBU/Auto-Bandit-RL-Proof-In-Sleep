import BanditRLProof.OnlineFixedExponential

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, pp. 79–81.
Construct a path from supporting vectors and check every prediction through the terminal point.
-/

open Finset BanditRL.OnlineGamma BanditRLProof.StochasticGradientBandit

noncomputable section

namespace BanditRL.OnlineEntropy.KLBoundary

def egRun {d : ℕ} (η : ℝ) (ℓ : ℕ → (Fin d → ℝ) → ℝ)
    (x g : ℕ → Fin d → ℝ) (T : ℕ) : Prop :=
  0 < η ∧ (∀ j, x 0 j = 1 / (d : ℝ)) ∧
    ∀ t < T, x t ∈ nonnegativeMassSimplex d 1 ∧
      (∀ u ∈ nonnegativeMassSimplex d 1, ℓ t (x t) +
        (∑ j, g t j * (u j - x t j)) ≤ ℓ t u) ∧
      ∀ j, x (t+1) j = x t j * Real.exp (-η * g t j) /
        ∑ i, x t i * Real.exp (-η * g t i)

theorem eg_run_exists {d : ℕ} [NeZero d] {η : ℝ} (hη : 0 < η)
    (ℓ : ℕ → (Fin d → ℝ) → ℝ) (T : ℕ)
    (hℓ : ∀ t < T, ∀ v ∈ nonnegativeMassSimplex d 1, ∃ b : Fin d → ℝ,
      ∀ u ∈ nonnegativeMassSimplex d 1, ℓ t v + (∑ j, b j * (u j - v j)) ≤ ℓ t u) :
    ∃ g : ℕ → Fin d → ℝ, egRun η ℓ (egPredict (fun _ => η⁻¹) g) g T := by
  let a := fun _ : ℕ => η⁻¹
  have choose : ∃ g : ℕ → Fin d → ℝ,
      ∀ t < T, ∀ u ∈ nonnegativeMassSimplex d 1,
        ℓ t (egPredict a g t) + (∑ j, g t j * (u j - egPredict a g t j)) ≤ ℓ t u := by
    induction T with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨g,hg⟩ := ih (fun i hi => hℓ i (by omega))
      obtain ⟨b,hb⟩ := hℓ n (by omega) _ (eg_mass a g n).1
      let f := Function.update g n b
      have hpre (i : ℕ) (hi : i ≤ n) : egPredict a f i = egPredict a g i :=
        eg_fixed_prefix η f g i (fun k hk => Function.update_of_ne (by omega : k ≠ n) b g)
      refine ⟨f,fun t ht => ?_⟩
      rw [hpre t (by omega)]
      rcases (Nat.le_of_lt_succ ht).eq_or_lt with rfl|hlt
      · simpa only [f,Function.update_self] using hb
      · simpa only [f,Function.update_of_ne hlt.ne] using hg t hlt
  obtain ⟨g,hg⟩ := choose
  exact ⟨g,hη,eg_fixed_initial η g,fun t ht =>
    ⟨(eg_mass a g t).1,hg t ht,eg_fixed_step η g t⟩⟩

theorem eg_run_predict {d : ℕ} [NeZero d] {η : ℝ}
    {ℓ : ℕ → (Fin d → ℝ) → ℝ} {x g : ℕ → Fin d → ℝ} {T : ℕ}
    (run : egRun η ℓ x g T) (t : ℕ) (ht : t ≤ T) :
    x t = egPredict (fun _ => η⁻¹) g t := by
  induction t with
  | zero => exact funext fun j => (run.2.1 j).trans (eg_fixed_initial η g j).symm
  | succ t ih =>
    funext j
    rw [(run.2.2 t ht).2.2 j,ih (by omega),eg_fixed_step]

theorem eg_run_feasible {d : ℕ} [NeZero d] {η : ℝ}
    {ℓ : ℕ → (Fin d → ℝ) → ℝ} {x g : ℕ → Fin d → ℝ} {T : ℕ}
    (run : egRun η ℓ x g T) (t : ℕ) (ht : t ≤ T) :
    x t ∈ nonnegativeMassSimplex d 1 ∧ (∀ j, 0 < x t j) ∧
      0 < ∑ i, x t i * Real.exp (-η * g t i) := by
  have hm := eg_mass (fun _ => η⁻¹) g t
  rw [← eg_run_predict run t ht] at hm
  exact ⟨hm.1,hm.2,sum_pos (fun i _ => mul_pos (hm.2 i) (Real.exp_pos _)) univ_nonempty⟩

end BanditRL.OnlineEntropy.KLBoundary

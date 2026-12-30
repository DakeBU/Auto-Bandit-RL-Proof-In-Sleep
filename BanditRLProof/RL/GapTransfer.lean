import BanditRLProof.RL.ExcessWeight

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, p. 83.
Average the next gap under the true transition and sum over dates using the original policy.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

def tailTransfer {S A : ℕ} (M : Model (Fin S) (Fin A)) (v : ℕ → Fin S → ℝ)
    (j : ℕ) (p : Fin S × Fin A) : ℝ := ∫ z, v (j+1) z ∂M.P j p

theorem transfer_mean {S A : ℕ} (M : Model (Fin S) (Fin A)) (s₀ : Fin S) (π : ℕ → Fin S → Fin A)
    (v : ℕ → Fin S → ℝ) (j : ℕ) :
    (∫ p, tailTransfer M v j p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j) =
      ∫ z, v (j+1) z ∂RL.BellmanRank.stateLaw M (Measure.dirac s₀) π (j+1) := by
  have hp (i : ℕ) : Measurable (π i) := measurable_of_finite _
  haveI := (RL.BellmanRank.occupancy_laws M (Measure.dirac s₀) π hp (j+1)).1
  exact (RL.BellmanRank.next_mean M (Measure.dirac s₀) π hp j (v (j+1))
    Integrable.of_finite).symm

theorem transfer_step {S A : ℕ} (M : Model (Fin S) (Fin A)) (π : ℕ → Fin S → Fin A)
    (H : ℕ) (v : ℕ → Fin S → ℝ) (c : ℕ → Fin S × Fin A → ℝ)
    (j : ℕ) (hj : j < H) (s : Fin S)
    (hs : v j s ≤ c j (s,π j s) + (1 + (H:ℝ)⁻¹) * tailTransfer M v j (s,π j s)) :
    excessPower H j * v j s ≤
      (excessPower H j * c j (s,π j s) - (H:ℝ)⁻¹ * tailTransfer M v j (s,π j s)) +
      ∫ z, excessPower H (j+1) * v (j+1) z ∂M.P j (s,π j s) := by
  have h := (excess_horizon H j (by omega) hj.le).1
  refine (mul_le_mul_of_nonneg_left hs h).trans_eq ?_
  rw [integral_const_mul,← excess_increment]
  unfold tailTransfer
  ring

theorem gap_transfers {S A : ℕ} (M : Model (Fin S) (Fin A)) (s₀ : Fin S) (π : ℕ → Fin S → Fin A)
    (H : ℕ) (hH : 0 < H) (v : ℕ → Fin S → ℝ) (c : ℕ → Fin S × Fin A → ℝ)
    (ht : ∀ s, v H s = 0)
    (hs : ∀ j < H, ∀ s, v j s ≤ c j (s,π j s) +
      (1 + (H:ℝ)⁻¹) * tailTransfer M v j (s,π j s)) :
    (H:ℝ)⁻¹ * ∑ j ∈ range H, ∫ z, v (j+1) z ∂RL.BellmanRank.stateLaw M (Measure.dirac s₀) π (j+1) ≤
      ∑ j ∈ range H, excessPower H j * ∫ p, c j p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j := by
  let u := fun j s => excessPower H j * v j s
  let d := fun j p => excessPower H j * c j p - (H:ℝ)⁻¹ * tailTransfer M v j p
  have b := episode_unroll M s₀ π H u d (by intro s; simp [u,ht])
    (fun j hj z => transfer_step M π H v c j hj z (hs j hj z))
  let first : Fin H := ⟨0,hH⟩
  have h0 : u first s₀ = 0 := by simp [first,u,excessPower]
  change u first s₀ ≤ _ at b
  rw [h0] at b
  have hstep (j : ℕ) : (∫ p, d j p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j) =
      excessPower H j * (∫ p, c j p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j) -
      (H:ℝ)⁻¹ * ∫ z, v (j+1) z ∂RL.BellmanRank.stateLaw M (Measure.dirac s₀) π (j+1) := by
    haveI := (RL.BellmanRank.occupancy_laws M (Measure.dirac s₀) π
      (fun _ => measurable_of_finite _) j).2.1
    unfold d
    rw [integral_sub Integrable.of_finite Integrable.of_finite,
      integral_const_mul,integral_const_mul,transfer_mean]
  simp only [hstep,sum_sub_distrib] at b
  rw [Finset.mul_sum]
  exact sub_nonneg.mp b

theorem future_average {S A : ℕ} (M : Model (Fin S) (Fin A)) (s₀ : Fin S) (π : ℕ → Fin S → Fin A)
    (H : ℕ) (hH : 0 < H) (v : ℕ → Fin S → ℝ) (c : ℕ → Fin S × Fin A → ℝ)
    (hc : ∀ j < H, ∀ p, 0 ≤ c j p)
    (ht : ∀ s, v H s = 0)
    (hs : ∀ j < H, ∀ s, v j s ≤ c j (s,π j s) +
      (1 + (H:ℝ)⁻¹) * tailTransfer M v j (s,π j s)) :
    (H:ℝ)⁻¹ * ∑ j ∈ range H, ∫ z, v (j+1) z ∂RL.BellmanRank.stateLaw M (Measure.dirac s₀) π (j+1) ≤
      (Real.exp 1 - 1) * ∑ j ∈ range H, ∫ p, c j p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j := by
  refine (gap_transfers M s₀ π H hH v c ht hs).trans ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
    (excess_horizon H j hH (mem_range.mp hj).le).2
    (integral_nonneg fun p => hc j (mem_range.mp hj) p)

end BanditRLProof.RL.TabularExploration

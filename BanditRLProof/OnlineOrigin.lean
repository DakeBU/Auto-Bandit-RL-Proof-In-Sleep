import BanditRLProof.OnlineOriginProbe

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.7, p. 56.
Choose a single causal fraction rule for the whole horizon.
-/

open Finset BanditRL.OnlineLearning BanditRL.OnlineLinearization BanditRL.OnlineCombine
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace BanditRL.OnlineOrigin

def originFraction (A : LinearPolicy (E := E)) (a : ℝ) : LinearPolicy (E := E) :=
  fun t h => (a - linearCost A (Function.extend Fin.val h (fun _ => 0)) 0 t)⁻¹ • A t h

theorem strict_fraction (A : LinearPolicy (E := E)) (a : ℝ) (g : ℕ → E) (t : ℕ) :
    linearRun (originFraction A a) g t =
      (a - linearCost A g 0 t)⁻¹ • linearRun A g t := by
  let z : ℕ → E := Function.extend Fin.val (fun i : Fin t => g i.val) (fun _ => 0)
  have hp : ∀ i < t, z i = g i := by
    intro i hi
    exact Fin.val_injective.extend_apply (fun i : Fin t => g i.val) (fun _ => 0) ⟨i,hi⟩
  change (a - linearCost A z 0 t)⁻¹ • linearRun A g t = _
  rw [strict_cost A z g t hp]

theorem prefix_from_terminal (A : LinearPolicy (E := E)) (T : ℕ) (L : ℝ) (hL : 0 < L) (a : ℝ)
    (safe : ∀ g : ℕ → E, (∀ i < T, ‖g i‖ ≤ L) → linearCost A g 0 T ≤ a)
    (g : ℕ → E) (t : ℕ) (ht : t ≤ T) (hg : ∀ i < t, ‖g i‖ ≤ L) :
    linearCost A g 0 t ≤ a := by
  let z : ℕ → E := fun i => if i < t then g i else 0
  have hp : ∀ i < t, z i = g i := fun i hi => if_pos hi
  have hz : ∀ i < T, ‖z i‖ ≤ L := by
    intro i _
    by_cases h : i < t
    · rw [hp i h]
      exact hg i h
    · simp [z, h, hL.le]
  rw [← strict_cost A z g t hp]
  refine le_trans ?_ (safe z hz)
  rw [null_cost,null_cost]
  apply le_of_eq
  apply sum_subset (range_mono ht)
  intro i _ hi
  have h : ¬i < t := fun hl => hi (mem_range.mpr hl)
  simp [z,h]

theorem terminal_fraction (A : LinearPolicy (E := E)) (T : ℕ) (L : ℝ) (hL : 0 < L) (a : ℝ)
    (safe : ∀ g : ℕ → E, (∀ i < T, ‖g i‖ ≤ L) → linearCost A g 0 T ≤ a)
    (g : ℕ → E) (t : ℕ) (ht : t < T) (hg : ∀ i < t, ‖g i‖ ≤ L) :
    linearRun A g t = (a - linearCost A g 0 t) • linearRun (originFraction A a) g t ∧
      ‖linearRun (originFraction A a) g t‖ ≤ 1/L := by
  have hs : ∀ z : ℕ → E, (∀ i < t+1, ‖z i‖ ≤ L) → linearCost A z 0 (t+1) ≤ a :=
    fun z hz => prefix_from_terminal A T L hL a safe z (t+1) ht hz
  rw [strict_fraction]
  exact rescale_action L hL _ _ (last_round_cap A L hL a t hs g hg)

theorem theorem_5_7 (A : LinearPolicy (E := E)) (L : ℝ) (hL : 0 < L) (ε : ℕ → ℝ)
    (he : ∀ t, 1 ≤ t → 0 ≤ ε t) (hm : MonotoneOn ε (Set.Ici 1))
    (safe : ∀ t, 1 ≤ t → ∀ z : ℕ → E, (∀ i < t, ‖z i‖ ≤ L) → linearCost A z 0 t ≤ ε t)
    (T : ℕ) :
    ∃ β : LinearPolicy (E := E), ∀ g : ℕ → E, ∀ t < T, (∀ i < t, ‖g i‖ ≤ L) →
      0 ≤ ε T - linearCost A g 0 t ∧
      linearRun A g t = (ε T - linearCost A g 0 t) • linearRun β g t ∧
      ‖linearRun β g t‖ ≤ 1/L := by
  refine ⟨originFraction A (ε T), ?_⟩
  intro g t ht hg
  have hT : 1 ≤ T := by omega
  have hpre : linearCost A g 0 t ≤ ε T := by
    by_cases h : t = 0
    · simpa [h, null_cost] using he T hT
    · exact (safe t (by omega) g hg).trans (hm (by change 1 ≤ t; omega) hT ht.le)
  exact ⟨sub_nonneg.mpr hpre, terminal_fraction A T L hL (ε T) (safe T hT) g t ht hg⟩

end BanditRL.OnlineOrigin

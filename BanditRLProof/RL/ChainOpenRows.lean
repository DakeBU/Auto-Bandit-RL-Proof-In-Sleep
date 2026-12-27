import BanditRLProof.RL.ChainJoint
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Approach any feasible table by scaling towards rows with positive residual probabilities.
-/

open Filter Topology Finset MeasureTheory ProbabilityTheory
open BanditRLProof.DiscountedRL
open scoped ContDiff
noncomputable section
namespace BanditRLProof.PolicyGradient

def chainOpenRows (H : ℕ) : Set (EuclideanSpace ℝ (Fin (H+2) × Fin 3)) :=
  {x | (∀ s i, x (s,i) ∈ Set.Ioo (0:ℝ) 1) ∧ ∀ s, ∑ i, x (s,i) < 1}

theorem chain_open_rows_open (H : ℕ) :
    IsOpen (chainOpenRows H) := by
  have hs : chainOpenRows H =
      (⋂ s, ⋂ i, (fun x : EuclideanSpace ℝ (Fin (H+2) × Fin 3) => x (s,i)) ⁻¹'
        Set.Ioo (0:ℝ) 1) ∩
      (⋂ s, (fun x : EuclideanSpace ℝ (Fin (H+2) × Fin 3) => ∑ i, x (s,i)) ⁻¹'
        Set.Iio (1:ℝ)) := by
    ext x
    simp [chainOpenRows]
  have hc (s : Fin (H+2)) (i : Fin 3) :
      Continuous (fun x : EuclideanSpace ℝ (Fin (H+2) × Fin 3) => x (s,i)) :=
    (EuclideanSpace.proj (s,i) : EuclideanSpace ℝ (Fin (H+2) × Fin 3) →L[ℝ] ℝ).continuous
  rw [hs]
  exact (isOpen_iInter_of_finite fun s =>
    isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (hc s i)).inter
      (isOpen_iInter_of_finite fun s => isOpen_Iio.preimage
        (continuous_finset_sum _ fun i _ => hc s i))

theorem chain_open_rows_subset (H : ℕ) :
    chainOpenRows H ⊆ chainTableSet H := by
  exact fun _ hx => ⟨hx.1,fun s => (hx.2 s).le⟩

theorem chain_shrink_rows (H : ℕ) (x : EuclideanSpace ℝ (Fin (H+2) × Fin 3)) (hx : x ∈ chainTableSet H)
    (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    t • x ∈ chainOpenRows H := by
  constructor
  · intro s i
    obtain ⟨hu,hv⟩ := hx.1 s i
    change t * x (s,i) ∈ Set.Ioo (0:ℝ) 1
    exact ⟨mul_pos ht.1 hu,(mul_le_of_le_one_left hu.le ht.2.le).trans_lt hv⟩
  · intro s
    change ∑ i, t * x (s,i) < 1
    rw [← Finset.mul_sum]
    exact (mul_le_of_le_one_right ht.1.le (hx.2 s)).trans_lt ht.2

theorem chain_rows_closure (H : ℕ) (x : EuclideanSpace ℝ (Fin (H+2) × Fin 3)) (hx : x ∈ chainTableSet H) :
    x ∈ closure (chainOpenRows H) := by
  have ht : Tendsto (fun t : ℝ => t • x) (𝓝[<] (1:ℝ)) (𝓝 x) := by
    simpa [ContinuousWithinAt] using (continuousAt_id.smul (continuousAt_const (y := x)) :
      ContinuousAt (fun t : ℝ => t • x) 1).continuousWithinAt (s := Set.Iio 1)
  apply mem_closure_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
  exact chain_shrink_rows H x hx t ht

end BanditRLProof.PolicyGradient

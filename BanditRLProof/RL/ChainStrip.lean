import BanditRLProof.RL.ForwardChain
import BanditRLProof.RL.ChainWitness
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Normalize the forward recursion at the reflecting boundary. The normalized terms are positive and nondecreasing through the terminal index.
-/

open Finset MeasureTheory ProbabilityTheory
open BanditRLProof.DiscountedRL
open scoped ContDiff
noncomputable section
namespace BanditRLProof.PolicyGradient

def chainRight (H : ℕ) (x : EuclideanSpace ℝ (Fin (H+2) × Fin 3)) (i : ℕ) : ℝ :=
  x (chainIndex H i,0)

def chainStrip (H : ℕ) : Set (EuclideanSpace ℝ (Fin (H+2) × Fin 3)) :=
  {x | ∀ i ≤ H+1, chainRight H x i ∈ Set.Ioo (0:ℝ) 1}

def chainBasis (H : ℕ) (x : EuclideanSpace ℝ (Fin (H+2) × Fin 3)) : ℕ → ℝ
  | 0 => 1
  | 1 => (chainDiscount H)⁻¹
  | j+2 => (chainBasis H x (j+1) / chainDiscount H -
      (1-chainRight H x (j+1)) * chainBasis H x j) / chainRight H x (j+1)

theorem chain_right_smooth (H i : ℕ) :
    ContDiff ℝ ∞ (fun x => chainRight H x i) := by
  exact (EuclideanSpace.proj (chainIndex H i,0) :
    EuclideanSpace ℝ (Fin (H+2) × Fin 3) →L[ℝ] ℝ).contDiff

theorem chain_strip_open (H : ℕ) :
    IsOpen (chainStrip H) := by
  have he : chainStrip H = ⋂ i ∈ Finset.range (H+2),
      (fun x => chainRight H x i) ⁻¹' Set.Ioo (0:ℝ) 1 := by
    ext x
    simp [chainStrip,Nat.lt_succ_iff]
  rw [he]
  exact isOpen_biInter_finset fun i _ =>
    isOpen_Ioo.preimage (chain_right_smooth H i).continuous

theorem chain_discount_positive (H : ℕ) (h : 1 ≤ H) :
    0 < chainDiscount H := by
  have : 0 < H := by omega
  unfold chainDiscount
  positivity

theorem chain_basis_rise (H : ℕ) (h : 1 ≤ H) (x : EuclideanSpace ℝ (Fin (H+2) × Fin 3))
    (hx : x ∈ chainStrip H) (i : ℕ) (hi : i ≤ H) :
    1 ≤ chainBasis H x i ∧ chainBasis H x i ≤ chainBasis H x (i+1) := by
  have hc := chain_discount_positive H h
  have hd := (chain_discount_range H).2
  induction i with
  | zero =>
    rw [chainBasis, chainBasis]
    exact ⟨le_rfl,(one_le_inv₀ hc).mpr hd.le⟩
  | succ j ih =>
    obtain ⟨ha,hb⟩ := ih (by omega)
    obtain ⟨hp,hp'⟩ := hx (j+1) (by omega)
    refine ⟨ha.trans hb, ?_⟩
    rw [chainBasis, le_div_iff₀ hp]
    have hpos := zero_le_one.trans (ha.trans hb)
    have hlarge : chainBasis H x (j+1) ≤ chainBasis H x (j+1) / chainDiscount H :=
      (le_div_iff₀ hc).mpr (mul_le_of_le_one_right hpos hd.le)
    nlinarith only [hlarge, mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hp'.le)]

end BanditRLProof.PolicyGradient

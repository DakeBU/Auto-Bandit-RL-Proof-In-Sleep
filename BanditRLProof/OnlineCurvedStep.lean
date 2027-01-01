import BanditRLProof.OnlineSubgradientPolicy
import BanditRLProof.OnlineStrongAttainment
import BanditRLProof.OnlineLipschitzSubgradient
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 4.7, Corollary 4.8 and Remark 4.9, pp. 19–20, 34–35 and 37–38.
Theorem 4.7. Strengthen the loss gap at any global subgradient on the carrier. With step 1/(b+μ), the current curvature cancels from the coefficient on the old squared distance.
-/

open Set Finset BanditRL.OnlineConvex
open scoped NNReal
noncomputable section
namespace BanditRL.OnlineSubgradientPolicy

def curvedStep (μ : ℕ → ℝ) (t : ℕ) : ℝ :=
  (∑ i ∈ range (t+1), μ i)⁻¹

theorem curvature_gap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (f : E → EReal)
    (hf : BanditRL.OnlineSubgradientDescent.SubdifferentiableOn V f) (μ : ℝ) (hm : 0 < μ)
    (hc : curvature f V.carrier μ)
    (x : E) (hx : x ∈ V.carrier) (g : E) (hg : g ∈ SourceSubdifferential f x)
    (u : E) (hu : u ∈ V.carrier) :
    (f x).toReal - (f u).toReal ≤ inner ℝ g (x-u) - μ/2 * ‖x-u‖^2 := by
  have hd : V.carrier ⊆ effectiveDomain f := by
    intro z hz
    obtain ⟨a,ha⟩ := hf.2 z hz
    exact subgradient_point_finite f hf.1 z a ha
  have h := stronglyConvex_support_growth f V.carrier μ hf.1 hc.1 hd hm.le hc.2
    x hx (innerSL ℝ g) (fun z _ => hg z) u hu
  change (f x).toReal + inner ℝ g (u-x) + μ/2 * ‖u-x‖^2 ≤ (f u).toReal at h
  rw [norm_sub_rev u x,inner_sub_right] at h
  rw [inner_sub_right]
  linarith

theorem prefix_positive (μ : ℕ → ℝ) (t : ℕ) (hm : ∀ i ≤ t, 0 < μ i) :
    0 < ∑ i ∈ range (t+1), μ i := by
  exact Finset.sum_pos (fun i hi => hm i (Nat.le_of_lt_succ (mem_range.mp hi)))
    (nonempty_range_iff.mpr (Nat.succ_ne_zero t))

theorem constant_step (μ : ℝ) (t : ℕ) :
    curvedStep (fun _ => μ) t = ((t+1:ℝ)*μ)⁻¹ := by
  simp [curvedStep]

theorem potential_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (f : E → EReal)
    (hf : BanditRL.OnlineSubgradientDescent.SubdifferentiableOn V f) (μ : ℝ) (hm : 0 < μ)
    (hc : curvature f V.carrier μ)
    (b : ℝ) (hb : 0 ≤ b) (x : E) (hx : x ∈ V.carrier)
    (g : E) (hg : g ∈ SourceSubdifferential f x) (u : E) (hu : u ∈ V.carrier) :
    (f x).toReal - (f u).toReal ≤
      b * ‖x-u‖^2 / 2 - (b+μ) *
        ‖BanditRL.OnlineGradientDescent.project V (x - (b+μ)⁻¹ • g) - u‖^2 / 2 +
      ‖g‖^2 / (b+μ) / 2 := by
  have hp := add_pos_of_nonneg_of_pos hb hm
  have h := (BanditRL.OnlineSubgradientDescent.lemma_2_31 V f hf _ (inv_pos.mpr hp)
    x u hu g hg).2
  have hi := mul_le_mul_of_nonneg_left h hp.le
  rw [← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul] at hi
  apply (curvature_gap V f hf μ hm hc x hx g hg u hu).trans
  apply (sub_le_sub hi (le_refl (μ/2 * ‖x-u‖^2))).trans
  apply le_of_eq
  field_simp
  ring

end BanditRL.OnlineSubgradientPolicy

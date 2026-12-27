import BanditRLProof.RL.ChainExtension
import BanditRLProof.RL.ChainLeibniz
import BanditRLProof.RL.ForwardChain
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Use equalities on neighborhoods and smoothness on an open set to estimate ordinary iterated derivative norms.
-/

open Finset Filter Topology
open scoped ContDiff
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem local_scale_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) (x : E) (hx : x ∈ U)
    (f g : E → ℝ) (a : ℝ) (ha : 0 ≤ a) (he : ∀ y ∈ U, f y = a*g y) (m : ℕ) :
    ‖iteratedFDeriv ℝ m f x‖ = a * ‖iteratedFDeriv ℝ m g x‖ := by
  have hs (i : ℕ) : iteratedFDeriv ℝ i (a • g) = a • iteratedFDeriv ℝ i g := by
    induction i with
    | zero =>
      rw [iteratedFDeriv_zero_eq_comp,iteratedFDeriv_zero_eq_comp]
      funext y
      simp only [Function.comp_apply,Pi.smul_apply,map_smul]
    | succ i ih =>
      rw [iteratedFDeriv_succ_eq_comp_left,iteratedFDeriv_succ_eq_comp_left,
        ih,fderiv_const_smul_field (𝕜 := ℝ) (f := iteratedFDeriv ℝ i g) a]
      funext y
      simp only [Function.comp_apply,Pi.smul_apply,map_smul]
  have heq : f =ᶠ[𝓝 x] a • g := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact he y hy
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ heq m).eq_of_nhds,hs,Pi.smul_apply,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]

theorem local_add_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) (x : E) (hx : x ∈ U)
    (f g : E → ℝ) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (fun y => f y + g y) x‖ ≤
      ‖iteratedFDeriv ℝ m f x‖ + ‖iteratedFDeriv ℝ m g x‖ := by
  have hm : (m : WithTop ℕ∞) ≤ ∞ := by
    exact_mod_cast WithTop.coe_le_coe.mpr (le_top (a := (m : ℕ∞)))
  rw [fun_iteratedFDeriv_add_apply ((hf.contDiffAt (hU.mem_nhds hx)).of_le hm)
    ((hg.contDiffAt (hU.mem_nhds hx)).of_le hm)]
  exact norm_add_le _ _

end BanditRLProof.PolicyGradient

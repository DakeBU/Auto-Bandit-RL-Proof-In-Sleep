import BanditRLProof.OnlineSubgradientBasic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, pp. 60-61.
Read the subgradient comparison on a set of finite values and cut away points that cannot improve the loss.
-/

open Finset

noncomputable section

namespace BanditRL.OnlineConvex

theorem equation_6_1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → EReal} {x g : E} (V : Set E) (hx : ∃ a : ℝ, f x = (a : EReal))
    (hf : ∀ u ∈ V, ∃ a : ℝ, f u = (a : EReal))
    (hg : g ∈ SourceSubdifferential f x) :
    ∀ u ∈ V, (f x).toReal - (f u).toReal ≤ inner ℝ g (x - u) := by
  intro u hu
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hf u hu
  have h := hg u
  rw [ha,hb,← EReal.coe_add,EReal.coe_le_coe_iff,inner_sub_right] at h
  rw [ha,hb,EReal.toReal_coe,EReal.toReal_coe,inner_sub_right]
  linarith

theorem improvement_cut {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → EReal} {x g : E} (V : Set E) (hx : ∃ a : ℝ, f x = (a : EReal))
    (hf : ∀ u ∈ V, ∃ a : ℝ, f u = (a : EReal))
    (hg : g ∈ SourceSubdifferential f x) :
    {u ∈ V | (f u).toReal < (f x).toReal} ⊆ {u | inner ℝ g (u - x) < 0} := by
  rintro u ⟨hu,less⟩
  have h := equation_6_1 V hx hf hg u hu
  change inner ℝ g (u - x) < 0
  rw [inner_sub_right] at h ⊢
  linarith

theorem zero_support_min {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → EReal} {x : E} (V : Set E) (hx : ∃ a : ℝ, f x = (a : EReal))
    (hf : ∀ u ∈ V, ∃ a : ℝ, f u = (a : EReal))
    (hg : (0:E) ∈ SourceSubdifferential f x) :
    IsMinOn (fun z => (f z).toReal) V x := by
  intro u hu
  have h := equation_6_1 V hx hf hg u hu
  rw [inner_zero_left] at h
  exact sub_nonpos.mp h

end BanditRL.OnlineConvex

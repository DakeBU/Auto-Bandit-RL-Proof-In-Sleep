import BanditRLProof.OnlineLogisticExp

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, pp. 125–126 and 139, Example 7.37, Proposition 7.38, Remark 7.40 and Problem 7.7.
Extend chords to prove constancy on the whole space, including the infinite loss.
-/

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader BanditRLProof.OFUL

noncomputable section

namespace BanditRL.OnlineLearning.ExpConcavity

theorem exp_weight_injective {a : ℝ} (ha : 0 < a) {s t : EReal} (hs : s ≠ ⊥) (ht : t ≠ ⊥)
    (h : expWeight a s = expWeight a t) : s = t := by
  by_cases hu : s = ⊤
  · subst s
    by_cases hv : t = ⊤
    · exact hv.symm
    rw [exp_weight_top,expWeight,if_neg hv] at h
    exact ((Real.exp_pos _).ne h).elim
  by_cases hv : t = ⊤
  · subst t
    rw [exp_weight_top,expWeight,if_neg hu] at h
    exact ((Real.exp_pos _).ne' h).elim
  simp only [expWeight,if_neg hu,if_neg hv] at h
  have h' := mul_left_cancel₀ (neg_ne_zero.mpr ha.ne') (Real.exp_injective h)
  rw [← EReal.coe_toReal hu hs, ← EReal.coe_toReal hv ht, h']

theorem global_concave_nonneg {E : Type*} [AddCommGroup E] [Module ℝ E]
    {g : E → ℝ} (hg : ConcaveOn ℝ Set.univ g) (hn : ∀ x, 0 ≤ g x)
    (x y : E) : g x = g y := by
  have le (u v : E) : g v ≤ g u := by
    by_contra! h
    have hp : 0 < g v := (hn u).trans_lt h
    let b := (1 + g u / g v) / 2
    have hq : g u / g v < 1 := (div_lt_one hp).mpr h
    have h0 : 0 < b := by unfold b; have := hn u; positivity
    have h1 : 0 < 1 - b := by unfold b; linarith
    have hv : g u < b * g v := (div_lt_iff₀ hp).mp (by unfold b; linarith)
    let z := (1 - b)⁻¹ • (u - b • v)
    have hz : (1 - b) • z + b • v = u := by
      unfold z
      rw [smul_inv_smul₀ h1.ne',sub_add_cancel]
    have H := hg.2 (mem_univ z) (mem_univ v) h1.le h0.le (sub_add_cancel 1 b)
    rw [hz,smul_eq_mul,smul_eq_mul] at H
    linarith [mul_nonneg h1.le (hn z)]
  exact le_antisymm (le y x) (le x y)

theorem global_exp_constant {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a : ℝ} {f : E → EReal} (hf : IsExpConcaveOn Set.univ a f)
    (x y : E) : f x = f y := by
  exact exp_weight_injective hf.1 (hf.2.1 x) (hf.2.1 y)
    (global_concave_nonneg hf.2.2 (fun z => exp_weight_nonneg a (f z)) x y)

theorem global_exp_cases {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a : ℝ} {f : E → EReal} (hf : IsExpConcaveOn Set.univ a f) :
    (∀ x, f x = ⊤) ∨ ∃ c : ℝ, ∀ x, f x = (c : EReal) := by
  by_cases h : f 0 = ⊤
  · exact Or.inl fun x => (global_exp_constant hf x 0).trans h
  exact Or.inr ⟨(f 0).toReal,fun x =>
    (global_exp_constant hf x 0).trans (EReal.coe_toReal h (hf.2.1 0)).symm⟩

end BanditRL.OnlineLearning.ExpConcavity

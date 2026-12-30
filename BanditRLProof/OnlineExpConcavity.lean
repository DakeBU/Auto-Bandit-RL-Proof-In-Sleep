import BanditRLProof.OnlineNewtonComparison

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, pp. 123–124, Remark 7.30, Definition 7.31 and Propositions 7.32–7.34.
Define exponential concavity for losses that may take positive infinity.
-/

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader BanditRLProof.OFUL

noncomputable section

namespace BanditRL.OnlineLearning.ExpConcavity

def expWeight (a : ℝ) (z : EReal) : ℝ :=
  if z = ⊤ then 0 else Real.exp (-a * z.toReal)

def IsExpConcaveOn {E : Type*} [AddCommGroup E] [Module ℝ E] (V : Set E) (a : ℝ) (f : E → EReal) : Prop :=
  0 < a ∧ (∀ x, f x ≠ ⊥) ∧ ConcaveOn ℝ V (fun x => expWeight a (f x))

theorem exp_weight_top (a : ℝ) : expWeight a ⊤ = 0 := by
  simp [expWeight]

theorem exp_weight_real (a z : ℝ) : expWeight a (z : EReal) = Real.exp (-a*z) := by
  simp [expWeight]

theorem exp_weight_nonneg (a : ℝ) (z : EReal) : 0 ≤ expWeight a z := by
  unfold expWeight
  split
  · exact le_rfl
  · exact (Real.exp_pos _).le

theorem exp_concave_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (V : Set E) (a : ℝ) (f : E → EReal) (ha : 0 < a) (hb : ∀ x, f x ≠ ⊥) :
    IsExpConcaveOn V a f ↔ Convex ℝ V ∧ ∀ x ∈ V, ∀ y ∈ V, ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u+v=1 →
      u * expWeight a (f x) + v * expWeight a (f y) ≤ expWeight a (f (u • x + v • y)) := by
  constructor
  · intro h
    exact ⟨h.2.2.1,fun _ hx _ hy _ _ hu hv huv => h.2.2.2 hx hy hu hv huv⟩
  · intro h
    exact ⟨ha,hb,h.1,fun _ hx _ hy _ _ hu hv huv => h.2 _ hx _ hy _ _ hu hv huv⟩

end BanditRL.OnlineLearning.ExpConcavity

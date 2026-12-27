import BanditRLProof.OnlineSelfRestriction

/-!
Francesco Orabona, arXiv 1912.13213v10, Definition 4.26 and Remark 4.27, pp. 16–17, 41 and 43–45.
For nonnegative s any global lower bound gives a relaxed estimate. At a global minimizer, the entire subdifferential equals the singleton zero.
-/

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
noncomputable section
namespace BanditRL.OnlineSmallLoss

theorem self_lower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : E → ℝ) (f : E → EReal) (V : Set E) (s : ℝ) (hf : SelfBoundedOn p f V s) (hs : 0 ≤ s)
    (b : ℝ) (hb : ∀ y, (b : EReal) ≤ f y) (x : E) (hx : x ∈ V)
    (g : E) (hg : g ∈ SourceSubdifferential f x) :
    dualSize p g ^ 2 ≤ 2 * s * ((f x).toReal - b) := by
  have lo : b ≤ (⨅ y, f y).toReal := by
    apply EReal.coe_le_coe_iff.mp
    rw [finite_floor f hf.2.1 hf.2.2.1]
    exact le_iInf hb
  exact (hf.2.2.2.2 x hx g hg).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_left lo _) (by positivity))

theorem self_minimum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (p : E → ℝ) (f : E → EReal) (V : Set E) (s : ℝ) (hf : SelfBoundedOn p f V s)
    (x : E) (hx : x ∈ V) (hm : ∀ y, f x ≤ f y) :
    SourceSubdifferential f x = {0} := by
  have he : (⨅ y, f y) = f x := le_antisymm (iInf_le f x) (le_iInf hm)
  ext g
  constructor
  · intro hg
    have hu := hf.2.2.2.2 x hx g hg
    rw [he, sub_self, mul_zero] at hu
    exact Set.mem_singleton_iff.mpr
      ((dual_norm_law hf.1).2.1 g |>.mp (by nlinarith [sq_nonneg (dualSize p g)]))
  · intro hg
    obtain rfl := Set.mem_singleton_iff.mp hg
    intro y
    simpa using hm y

end BanditRL.OnlineSmallLoss

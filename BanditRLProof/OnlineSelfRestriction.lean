import BanditRLProof.OnlineSelfBounded

/-!
Francesco Orabona, arXiv 1912.13213v10, Definition 4.26 and Remark 4.27, pp. 16–17, 41 and 43–45.
A smaller test set retains the same infimum. On a convex set, combine global supports at intermediate points to prove convexity of the finite part.
-/

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
noncomputable section
namespace BanditRL.OnlineSmallLoss

theorem self_mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : E → ℝ) (f : E → EReal) (V : Set E) (s : ℝ) (hf : SelfBoundedOn p f V s)
    (U : Set E) (hu : U ⊆ V) (r : ℝ) (hr : s ≤ r) :
    SelfBoundedOn p f U r := by
  refine ⟨hf.1,hf.2.1,hf.2.2.1,fun x hx => hf.2.2.2.1 x (hu hx),?_⟩
  intro x hx g hg
  exact (hf.2.2.2.2 x (hu hx) g hg).trans
    (mul_le_mul_of_nonneg_right (by linarith)
      (sub_nonneg.mpr (self_gap p f V s hf x (hu hx)).2))

theorem self_chord {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : E → ℝ) (f : E → EReal) (V : Set E) (s : ℝ) (hf : SelfBoundedOn p f V s)
    (hv : Convex ℝ V) :
    V ⊆ effectiveDomain f ∧ ConvexOn ℝ V (fun x => (f x).toReal) := by
  refine ⟨?_, BanditRL.OnlineBregman.finitePart_convex_of_subdifferentiable
    f V hv hf.2.1 hf.2.2.2.1⟩
  intro x hx
  obtain ⟨g,hg⟩ := hf.2.2.2.1 x hx
  exact subgradient_point_finite f hf.2.1 x g hg

end BanditRL.OnlineSmallLoss

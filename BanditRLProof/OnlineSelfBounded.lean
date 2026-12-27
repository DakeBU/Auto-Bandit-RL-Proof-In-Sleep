import BanditRLProof.OnlineBregmanExtended
import BanditRLProof.OnlineDualSize
import BanditRLProof.OnlineSubgradientDescent
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Definition 4.26 and Remark 4.27, pp. 16–17, 41 and 43–45.
Take the global infimum in the extended reals. A lower bound and a finite witness exclude both infinities. Global support at a tested point ensures finite value there.
-/

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
noncomputable section
namespace BanditRL.OnlineSmallLoss

def SelfBoundedOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : E → ℝ) (f : E → EReal) (V : Set E) (s : ℝ) : Prop :=
  normLaw p ∧ SourceProper f ∧ (∃ b : ℝ, ∀ y, (b : EReal) ≤ f y) ∧
    (∀ x ∈ V, (SourceSubdifferential f x).Nonempty) ∧
    ∀ x ∈ V, ∀ g ∈ SourceSubdifferential f x,
      dualSize p g ^ 2 ≤ 2 * s * ((f x).toReal - (⨅ y, f y).toReal)

theorem finite_floor {E : Type*} (f : E → EReal)
    (hp : SourceProper f) (hb : ∃ b : ℝ, ∀ y, (b : EReal) ≤ f y) :
    (((⨅ y, f y).toReal : ℝ) : EReal) = ⨅ y, f y := by
  obtain ⟨y, r, hy⟩ := hp.2
  obtain ⟨b, hb⟩ := hb
  have hi : (⨅ z, f z) < ⊤ :=
    lt_of_le_of_lt (iInf_le f y) (by rw [hy]; exact EReal.coe_lt_top r)
  have lo : ⊥ < (⨅ z, f z) :=
    lt_of_lt_of_le (EReal.bot_lt_coe b) (le_iInf hb)
  exact EReal.coe_toReal hi.ne lo.ne'

theorem self_gap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : E → ℝ) (f : E → EReal) (V : Set E) (s : ℝ) (hf : SelfBoundedOn p f V s) (x : E) (hx : x ∈ V) :
    f x = ((f x).toReal : EReal) ∧ (⨅ y, f y).toReal ≤ (f x).toReal := by
  obtain ⟨g,hg⟩ := hf.2.2.2.1 x hx
  have hxt : f x ≠ ⊤ := ne_of_lt (subgradient_point_finite f hf.2.1 x g hg)
  have he := EReal.coe_toReal hxt (hf.2.1.1 x)
  refine ⟨he.symm, EReal.coe_le_coe_iff.mp ?_⟩
  rw [finite_floor f hf.2.1 hf.2.2.1, he]
  exact iInf_le f x

end BanditRL.OnlineSmallLoss

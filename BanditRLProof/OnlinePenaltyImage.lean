import BanditRLProof.OnlinePenaltyCurvature

/-!
Francesco Orabona, arXiv 1912.13213v10, Definition 4.1 and Example 4.12, pp. 34 and 38.
Apply the strong support inequality on the whole space. Subtract the exact quadratic remainder to recover an original support. This gives equality of the two sets after translation.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace BanditRL.OnlineTraining

theorem penalty_pull {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : ℝ) (hm : 0 < μ) (f : E → ℝ) (hc : ConvexOn ℝ Set.univ f) (x g : E)
    (hg : g ∈ SourceSubdifferential (fun z => ((μ / 2 * ‖z‖^2 + f z : ℝ) : EReal)) x) :
    g - μ • x ∈ SourceSubdifferential (fun z => (f z : EReal)) x := by
  let F := fun z => ((μ / 2 * ‖z‖^2 + f z : ℝ) : EReal)
  have hf : SourceProper F := ⟨fun _ => EReal.coe_ne_bot _,0,_,rfl⟩
  have hd : Set.univ ⊆ effectiveDomain F := fun _ _ => EReal.coe_lt_top _
  have hstrong := penalty_chord μ f hc Set.univ convex_univ
  intro y
  have h := stronglyConvex_support_growth F Set.univ μ hf convex_univ hd hm.le hstrong.2
    x (Set.mem_univ _) (innerSL ℝ g) (fun z _ => hg z) y (Set.mem_univ _)
  change (F x).toReal + inner ℝ g (y-x) + μ/2 * ‖y-x‖^2 ≤ (F y).toReal at h
  simp only [F,EReal.toReal_coe] at h
  rw [penalty_expansion μ x y] at h
  rw [← EReal.coe_add,EReal.coe_le_coe_iff,inner_sub_left]
  linarith

theorem penalty_image {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : ℝ) (hm : 0 < μ) (f : E → ℝ) (hc : ConvexOn ℝ Set.univ f) (x : E) :
    SourceSubdifferential (fun z => ((μ / 2 * ‖z‖^2 + f z : ℝ) : EReal)) x =
      (fun b => μ • x + b) '' SourceSubdifferential (fun z => (f z : EReal)) x := by
  ext g
  constructor
  · intro hg
    exact ⟨g - μ • x,penalty_pull μ hm f hc x g hg,add_sub_cancel _ _⟩
  · rintro ⟨b,hb,rfl⟩
    exact penalty_push μ hm f x b hb

end BanditRL.OnlineTraining

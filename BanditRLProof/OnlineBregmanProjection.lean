import BanditRLProof.OnlineBregmanProximal

/-!
Orabona, arXiv 1912.13213v10, Definition 6.30, p. 76. Subtracting the affine tangent preserves strict convexity.
The set of minimizers has at most one element and may be empty.
-/

open BanditRL.OnlineBregman

noncomputable section

namespace BanditRL.OnlineConvex

/-- The set of minimizers with the comparison point in the first argument and the base fixed. -/
def bregmanProjection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : E → ℝ) (V : Set E) (x : E) : Set E :=
  {z | z ∈ V ∧ IsMinOn (fun y => divergence ψ y x) V z}

theorem strict_divergence {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E → ℝ} {X : Set E} (hs : StrictConvexOn ℝ X ψ) (x : E) :
    StrictConvexOn ℝ X (fun y => divergence ψ y x) := by
  refine ⟨hs.1,?_⟩
  intro y hy z hz hne a b ha hb hab
  have h := hs.2 hy hz hne ha hb hab
  have he : a • y + b • z - x = a • (y-x) + b • (z-x) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]
  simp only [divergence,he,map_add,map_smul,smul_eq_mul]
  simp only [smul_eq_mul] at h
  linarith only [h,congrArg (fun t => t * ψ x) hab]

theorem projection_unique :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ψ : E → ℝ) (X V : Set E), StrictConvexOn ℝ X ψ →
    DifferentiableOn ℝ ψ (interior X) → V ⊆ X → IsClosed V → Convex ℝ V →
    ∀ x ∈ interior X, (bregmanProjection ψ V x).Subsingleton ∧
      ((bregmanProjection ψ V x).Nonempty ↔ ∃! z, z ∈ bregmanProjection ψ V x) := by
  intro E inst ip fd ψ X V hs _ sub _ hv x _
  have ht := (strict_divergence hs x).subset sub hv
  have hu : (bregmanProjection ψ V x).Subsingleton :=
    fun _ hz _ hw => ht.eq_of_isMinOn hz.2 hw.2 hz.1 hw.1
  refine ⟨hu,?_,?_⟩
  · rintro ⟨z,hz⟩
    exact ⟨z,hz,fun _ hw => hu hw hz⟩
  · rintro ⟨z,hz,_⟩
    exact ⟨z,hz⟩

end BanditRL.OnlineConvex

import BanditRLProof.RL.PenroseMinimum

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 125–126.
Compare fitted data before comparing outputs. Construct the unique finite-dimensional inverse by a lift between orthogonal projections.
-/

open Set
open scoped InnerProductSpace
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem penrose_fit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F G H : E →ₗ[ℝ] E) (hg : PenrosePair F G) (hh : PenrosePair F H) (y : E) :
    F (G y) = F (H y) := by
  have a := penrose_residual F G hg y (G y - H y)
  have b := penrose_residual F H hh y (G y - H y)
  rw [map_sub, inner_sub_left] at a b
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left]
  linarith

theorem penrose_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F G H : E →ₗ[ℝ] E) (hg : PenrosePair F G) (hh : PenrosePair F H) :
    G = H := by
  apply LinearMap.ext
  intro y
  have hk : F (G y - H y) = 0 := by rw [map_sub, penrose_fit F G H hg hh, sub_self]
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left, penrose_kernel F G hg y _ hk, penrose_kernel F H hh y _ hk, sub_self]

theorem penrose_exists {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E →ₗ[ℝ] E) :
    ∃! G : E →ₗ[ℝ] E, PenrosePair F G := by
  let U := LinearMap.ker F
  let V := LinearMap.range F
  obtain ⟨B, hB⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  have hright (v : V) : F (B v) = (v : E) := by
    exact congrArg (fun w : V => (w : E)) (LinearMap.congr_fun hB v)
  let L : E →ₗ[ℝ] E := B.comp V.orthogonalProjection.toLinearMap
  let G : E →ₗ[ℝ] E := L - U.starProjection.toLinearMap.comp L
  have hL (y : E) : F (L y) = V.starProjection y := hright (V.orthogonalProjection y)
  have hFG (y : E) : F (G y) = V.starProjection y := by
    change F (L y - U.starProjection (L y)) = _
    have hu : F (U.starProjection (L y)) = 0 := U.starProjection_apply_mem _
    rw [map_sub, hL, hu, sub_zero]
  have hfix (x : E) : V.starProjection (F x) = F x :=
    Submodule.starProjection_eq_self_iff.mpr ⟨x, rfl⟩
  have hGF (x : E) : G (F x) = x - U.starProjection x := by
    have hu : L (F x) - x ∈ U := by
      change F (L (F x) - x) = 0
      rw [map_sub, hL, hfix, sub_self]
    have h := Submodule.starProjection_eq_self_iff.mpr hu
    rw [map_sub] at h
    change L (F x) - U.starProjection (L (F x)) = _
    rw [eq_add_of_sub_eq h]
    abel
  have hpair : PenrosePair F G := by
    refine ⟨fun x => (hFG (F x)).trans (hfix x), ?_, ?_, ?_⟩
    · intro y
      have hu := Submodule.starProjection_eq_self_iff.mpr (U.starProjection_apply_mem (L y))
      have hz : U.starProjection (G y) = 0 := by
        change U.starProjection (L y - U.starProjection (L y)) = 0
        rw [map_sub, hu, sub_self]
      rw [hGF, hz, sub_zero]
    · intro x y
      rw [hFG, hFG, V.inner_starProjection_left_eq_right]
    · intro x y
      rw [hGF, hGF, inner_sub_left, inner_sub_right, U.inner_starProjection_left_eq_right]
  exact ⟨G, hpair, fun H hh => penrose_unique F H G hh hpair⟩

end BanditRLProof.PolicyGradient

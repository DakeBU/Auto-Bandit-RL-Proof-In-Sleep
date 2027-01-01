import BanditRLProof.OnlineWeightCurvature

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, pp. 124–125, Theorem 7.35 (sufficiency only) and Example 7.36.
Separate the chord criterion from ambient sufficiency and compute the derivatives of squared distance.
-/

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader BanditRLProof.OFUL

noncomputable section

namespace BanditRL.OnlineLearning.ExpConcavity

theorem exp_concave_chords {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} (hV : Convex ℝ V) {a : ℝ} (ha : 0 < a)
    {f : E → ℝ} (hd : ∀ z ∈ V, DifferentiableAt ℝ f z)
    (hg : ∀ z ∈ V, DifferentiableAt ℝ (gradient f) z)
    {F : E → EReal} (hb : ∀ z, F z ≠ ⊥) (he : ∀ z ∈ V, F z = (f z : EReal)) :
    IsExpConcaveOn V a F ↔ ∀ x ∈ V, ∀ y ∈ V, ∀ t ∈ Ioo (0 : ℝ) 1,
      a * (weightSlope f x y t)^2 ≤ weightBend f x y t := by
  have eq : EqOn (fun z => expWeight a (F z)) (fun z => Real.exp (-a * f z)) V := by
    intro z hz
    simp only [he z hz,exp_weight_real]
  rw [← weight_path_criterion hV ha hd hg]
  exact ⟨fun h => h.2.2.congr eq, fun h => ⟨ha,hb,h.congr eq.symm⟩⟩

theorem exp_concave_of_hessian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} (hV : Convex ℝ V) {a : ℝ} (ha : 0 < a)
    {f : E → ℝ} (hd : ∀ z ∈ V, DifferentiableAt ℝ f z)
    (hg : ∀ z ∈ V, DifferentiableAt ℝ (gradient f) z)
    {F : E → EReal} (hb : ∀ z, F z ≠ ⊥) (he : ∀ z ∈ V, F z = (f z : EReal))
    (hh : ∀ z ∈ V, ∀ u : E, a * (inner ℝ (gradient f z) u)^2 ≤
      inner ℝ (fderiv ℝ (gradient f) z u) u) :
    IsExpConcaveOn V a F := by
  apply (exp_concave_chords hV ha hd hg hb he).2
  intro x hx y hy t ht
  exact hh _ (weight_path_mem hV hx hy (Ioo_subset_Icc_self ht)) (y - x)

theorem square_loss_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (y x : E) : HasGradientAt (fun z : E => ‖z - y‖^2) ((2:ℝ) • (x - y)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const y
  have g := (hasStrictFDerivAt_norm_sq (x - y)).hasFDerivAt.comp x h
  convert g using 1
  ext u
  simp [two_smul]

theorem square_loss_hessian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (y x : E) : HasFDerivAt (gradient (fun z : E => ‖z - y‖^2))
      ((2:ℝ) • (ContinuousLinearMap.id ℝ E)) x := by
  have eq : gradient (fun z : E => ‖z - y‖^2) = fun z => (2:ℝ) • (z - y) :=
    funext fun z => (square_loss_gradient y z).gradient
  rw [eq]
  exact ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const y).const_smul (2:ℝ)

end BanditRL.OnlineLearning.ExpConcavity

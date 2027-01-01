import BanditRLProof.RL.TableVector

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 116, 121–124.
Recover the Euclidean gradient by differentiating on individual coordinate lines. A simultaneous table update is the vector ascent step.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem gradient_table_vector {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (J : (S → A → ℝ) → ℝ) (θ : S → A → ℝ)
    (hd : DifferentiableAt ℝ (tableObjective J) (tableVector θ)) :
    gradient (tableObjective J) (tableVector θ) = tableVector (tableGradient J θ) := by
  ext ⟨s,a⟩
  let e := EuclideanSpace.single (s,a) (1 : ℝ)
  let c := fun t : ℝ => tableVector θ + t • e
  have hc : HasDerivAt c e 0 := by
    simpa [c] using (((hasDerivAt_id' (0:ℝ)).smul_const e).const_add (tableVector θ))
  have he : c 0 = tableVector θ := by simp [c]
  have hg : HasGradientAt (tableObjective J) (gradient (tableObjective J) (tableVector θ))
      (c 0) := he.symm ▸ hd.hasGradientAt
  have ht := (hasGradientAt_iff_hasFDerivAt.mp hg).comp_hasDerivAt 0 hc
  have hp : tableObjective J ∘ c = fun t : ℝ => J (θ + t • logitUnit s a) := by
    funext t
    change tableObjective J (tableVector θ + t • EuclideanSpace.single (s,a) (1:ℝ)) = _
    rw [← vector_coordinate_line]
    rfl
  rw [hp] at ht
  change _ = deriv (fun t : ℝ => J (θ + t • logitUnit s a)) 0
  rw [ht.deriv, InnerProductSpace.toDual_apply_apply]
  simpa using (EuclideanSpace.inner_single_right (s,a) (1:ℝ)
    (gradient (tableObjective J) (tableVector θ))).symm

theorem vector_trajectory_step {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (J : (S → A → ℝ) → ℝ) (η : ℝ) (θ : S → A → ℝ)
    (hd : Differentiable ℝ (tableObjective J)) (t : ℕ) :
    tableVector (gradientTrajectory J η θ (t+1)) =
      tableVector (gradientTrajectory J η θ t) +
        η • gradient (tableObjective J) (tableVector (gradientTrajectory J η θ t)) := by
  rw [gradient_table_vector J _ (hd _), gradientTrajectory]
  rfl

end BanditRLProof.PolicyGradient

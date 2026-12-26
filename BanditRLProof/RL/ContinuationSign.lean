import BanditRLProof.RL.PairedError
import BanditRLProof.RL.ZeroStageModel

/-!
Agarwal et al., June 27, 2026. The two identities on p. 102 in the proof of Proposition 8.9.
A realizable two-stage instance distinguishes the signs.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem continuation_sign :
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => 1)
  let φ := fun _ : Unit × Unit => u
  let ψ := fun _ : Unit => u
  let w := fun (g : Bool) (h : ℕ) => if g = true ∧ h = 1 then u else 0
  let q := fun (g : Bool) (h : ℕ) (_ : Unit × Unit) => if g = true ∧ h = 1 then (1:ℝ) else 0
  let π := fun (_ : Bool) (_ : ℕ) (_ : Unit) => ()
  let μ := Measure.dirac ()
  let x := ∫ z, φ z ∂pairLaw zeroStage μ (π false) 0
  let y := ∫ s, ψ s ∂stateLaw zeroStage μ (π false) 1
  ‖u‖ = 1 ∧ pairedScores 2 φ ψ (atStage zeroStage 2) 0 0 ∧
    realizes zeroStage 2 (q false) ∧
    (∀ g, consistent 2 (q g) (π g) ∧ pairedScores 2 φ ψ (q g) (w g) (w g) ∧
      ∀ h, ‖w g h‖ ≤ 1) ∧
    qError zeroStage μ 2 0 (π false) (q true) = -1 ∧
    ⟪featureBlocks x y,featureBlocks (w true 0 - 0) (w true 1 - 0)⟫ = 1 := by
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => 1)
  let φ := fun _ : Unit × Unit => u
  let ψ := fun _ : Unit => u
  let w := fun (g : Bool) (h : ℕ) => if g = true ∧ h = 1 then u else 0
  let q := fun (g : Bool) (h : ℕ) (_ : Unit × Unit) => if g = true ∧ h = 1 then (1:ℝ) else 0
  let π := fun (_ : Bool) (_ : ℕ) (_ : Unit) => ()
  let μ := Measure.dirac ()
  let x := ∫ z, φ z ∂pairLaw zeroStage μ (π false) 0
  let y := ∫ s, ψ s ∂stateLaw zeroStage μ (π false) 1
  change ‖u‖ = 1 ∧ pairedScores 2 φ ψ (atStage zeroStage 2) 0 0 ∧
    realizes zeroStage 2 (q false) ∧
    (∀ g, consistent 2 (q g) (π g) ∧ pairedScores 2 φ ψ (q g) (w g) (w g) ∧
      ∀ h, ‖w g h‖ ≤ 1) ∧
    qError zeroStage μ 2 0 (π false) (q true) = -1 ∧
    ⟪featureBlocks x y,featureBlocks (w true 0 - 0) (w true 1 - 0)⟫ = 1
  have huu : ⟪u,u⟫ = 1 := by
    change u.ofLp ⬝ᵥ star u.ofLp = 1
    simp [u,dotProduct]
  have hu : ‖u‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at huu
    nlinarith [norm_nonneg u]
  have hstar (h : ℕ) (hh : h < 2) : atStage zeroStage 2 h = fun _ => 0 := by
    have : h = 0 ∨ h = 1 := by omega
    rcases this with rfl|rfl <;> funext z <;>
      simp [atStage,bell,reverseData,zeroStage,envelope]
  have ho : pairedScores 2 φ ψ (atStage zeroStage 2) 0 0 := by
    intro h hh
    simp [hstar h hh,envelope]
  have hc (g : Bool) : consistent 2 (q g) (π g) :=
    ⟨fun _ => measurable_const,fun _ _ => ⟨measurable_const,fun _ _ => le_rfl⟩⟩
  have hp (g : Bool) : pairedScores 2 φ ψ (q g) (w g) (w g) := by
    intro h _
    by_cases ht : g = true ∧ h = 1 <;>
      simp [φ,ψ,q,w,ht,envelope,hu]
  haveI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  haveI := (occupancy_laws zeroStage μ _ (hc false).1 0).2.1
  haveI := (occupancy_laws zeroStage μ _ (hc false).1 1).1
  have hx : x = u := by simp [x,φ]
  have hy : y = u := by simp [y,ψ]
  refine ⟨hu,ho,fun h hh => ?_,fun g => ⟨hc g,hp g,?_⟩,?_,?_⟩
  · simp [hstar h hh,q]
  · intro h
    unfold w
    split <;> simp [hu]
  · have he := (paired_error zeroStage μ 2 φ ψ (q true) (w true) (w true) 0 0 (π false)
      measurable_const (fun _ => hu.le) measurable_const (fun _ => hu.le)
      (hp true) ho (hc false).1 0 (by decide)).2
    change qError zeroStage μ 2 0 (π false) (q true) =
      ⟪featureBlocks x y,featureBlocks (w true 0 - 0)
        (valueVector 2 0 1 - valueVector 2 (w true) 1)⟫ at he
    rw [he,hx,hy,blocks_inner]
    simp [w,valueVector,hu]
  · rw [hx,hy,blocks_inner]
    simp [w,hu]

end BanditRLProof.RL.BellmanRank

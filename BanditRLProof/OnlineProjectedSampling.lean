import BanditRLProof.OnlineIndexBudget
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 3.1 and Example 4.12, pp. 24 and 37–38.
The projected finite-sample gap uses matched loss and averaging weights. Recover the earlier fixed-step gap, strict-prefix causality and feasibility of the average.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace BanditRL.OnlineTraining

def projectedGap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) {N : ℕ} [NeZero N] (f : E → Fin N → ℝ)
    (α η : ℕ → ℝ) (x₁ : E) (p : SupportPolicy (E := E)) (T : ℕ) (u : E) : ℝ :=
  (∫ ω : Fin T → Fin N, empirical f ((range T).centerMass α
      (output V η (tapeLoss f α ω) x₁ p))
    ∂Measure.pi (fun _ : Fin T => (PMF.uniformOfFintype (Fin N)).toMeasure)) - empirical f u

theorem projected_full {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : ℕ} [NeZero N] (f : E → Fin N → ℝ) (α : ℕ → ℝ) (η : ℝ)
    (p : SupportPolicy (E := E)) (T : ℕ) (u : E) :
    projectedGap fullSpace f α (fun _ => η) 0 p T u = trainingGap f α α η p T u := by
  rfl

theorem projected_prefix {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) {N : ℕ} [NeZero N] (f : E → Fin N → ℝ) {T : ℕ}
    (α η : ℕ → ℝ) (x₁ : E) (p : SupportPolicy (E := E)) (t : ℕ) (ht : t ≤ T)
    (ω ω' : Fin T → Fin N) (heq : ∀ i : Fin T, i.val < t → ω i = ω' i) :
    output V η (tapeLoss f α ω) x₁ p t = output V η (tapeLoss f α ω') x₁ p t := by
  apply output_prefix _ _ _ _ _ _ _ _ (fun _ _ => rfl)
  intro j hj
  have h := hj.trans_le ht
  funext x
  simp only [tapeLoss,dif_pos h,heq ⟨j,h⟩ hj]

theorem projected_feasible {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) {N : ℕ} [NeZero N] (f : E → Fin N → ℝ) {T : ℕ} (ht : 0 < T)
    (α : ℕ → ℝ) (ha : ∀ t < T, 0 < α t) (η : ℕ → ℝ) (x₁ : E) (hx : x₁ ∈ V.carrier) (p : SupportPolicy (E := E))
    (ω : Fin T → Fin N) :
    (range T).centerMass α (output V η (tapeLoss f α ω) x₁ p) ∈ V.carrier := by
  have hpos : 0 < ∑ t ∈ range T, α t :=
    sum_pos (fun i hi => ha i (mem_range.mp hi)) ⟨0,mem_range.mpr ht⟩
  exact V.convex.centerMass_mem (fun i hi => (ha i (mem_range.mp hi)).le)
    hpos (fun t _ => output_mem V η (tapeLoss f α ω) x₁ p hx t)

end BanditRL.OnlineTraining

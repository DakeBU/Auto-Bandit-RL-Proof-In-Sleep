import BanditRLProof.OnlineBoxSample
import BanditRLProof.OnlineHinge
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset Set Filter
open BanditRL.OnlineConvex BanditRL.OnlineSubgradientPolicy BanditRL.OnlineTraining
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace Tests.OnlineBoxSampleCanary

open BanditRL.OnlineAdaGrad

abbrev Line := EuclideanSpace ℝ Unit
def pt (x : ℝ) : Line := WithLp.toLp 2 fun _ => x
def l : Unit → ℝ := fun _ => -1
def r : Unit → ℝ := fun _ => 1
def slope (j : Fin 2) : Line := pt (if j = 0 then 1 else -(1/2))
def cost (x : Line) (j : Fin 2) : ℝ := inner ℝ (slope j) x + 0

theorem zero_allowed (i : Unit) : (0 : Line) i ∈ Icc (l i) (r i) := by
  norm_num [l,r,Set.mem_Icc]

theorem interval (s : ℝ) (h : s ∈ Icc (-1:ℝ) 1) (i : Unit) :
    pt s i ∈ Icc (l i) (r i) := h

theorem target_box :
    ∃ V : BanditRL.OnlineGradientDescent.Domain Line, ∀ z, z ∈ V.carrier ↔ ∀ i, z i ∈ Icc (l i) (r i) :=
  box_as_domain l r 0 zero_allowed

theorem shared_first :
    boxSample l r 0 cost (fun _ : Fin 2 => 0) 1 =
      boxSample l r 0 cost (fun j : Fin 2 => j) 1 := by
  apply sample_box_prefix _ _ _ _ _ (by decide)
  intro j hj
  exact Fin.ext (by change 0 = j.val; omega)

theorem first_is_fixed (T : ℕ) (ω : Fin T → Fin 2) :
    boxSample l r 0 cost ω 0 = 0 := rfl

theorem fixed_side (T : ℕ) (ω : Fin T → Fin 2) (t : ℕ) :
    boxSample r r (pt 1) cost ω t = pt 1 := by
  ext i
  have h := sample_box_feasible r r (pt 1) (fun _ => ⟨le_rfl,le_rfl⟩) cost ω t i
  exact h.2.antisymm h.1

theorem unit_average (ω : Fin 1 → Fin 2) :
    (range 1).centerMass (fun _ => (1:ℝ)) (boxSample l r 0 cost ω) = 0 := by
  simp [Finset.centerMass,first_is_fixed]

theorem repeated_feasible (i : Unit) :
    ((range 4).centerMass (fun _ => (1:ℝ))
      (boxSample l r 0 cost (fun _ : Fin 4 => 1))) i ∈ Icc (l i) (r i) :=
  sample_box_average l r 0 zero_allowed cost (by decide) _ i

end Tests.OnlineBoxSampleCanary

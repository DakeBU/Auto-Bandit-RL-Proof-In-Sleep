import BanditRLProof.OnlineBoxRegret
import Tests.OnlineBoxPath
import Tests.OnlineBoxResponse
import Tests.OnlineBoxProjection
import Tests.OnlineBoxLinear
import Mathlib.Tactic

open Set Finset BanditRL BanditRL.OnlineConvex BanditRL.OnlineSubgradientPolicy
open scoped InnerProductSpace
noncomputable section
namespace Tests.OnlineBoxRegretCanary

open BanditRL.OnlineAdaGrad Tests.OnlineBoxPathCanary Tests.OnlineBoxResponseCanary Tests.OnlineBoxProjectionCanary Tests.OnlineBoxLinearCanary

def linearCosts (t : ℕ) (z : Line) : EReal := (inner ℝ (signal 1 t) z : EReal)

theorem linear_legal (t : ℕ) (z : Line) :
    signal 1 t ∈ SourceSubdifferential (linearCosts t) z := by
  intro y
  simp only [linearCosts,inner_sub_right,← EReal.coe_add,EReal.coe_le_coe_iff]
  linarith

theorem linear_convex (t : ℕ) : IsConvexExtended (linearCosts t) := by
  apply (convexExtended_coe_iff (fun z : Line => inner ℝ (signal 1 t) z)).mpr
  refine ⟨convex_univ,?_⟩
  intro x _ y _ r s _ _ _
  simp only [inner_add_right,real_inner_smul_right,smul_eq_mul,le_refl]

theorem explicit_linear_rate (T : ℕ) :
    (∑ t ∈ range T, (linearCosts t (boxPath low high (level (1/2)) (signal 1) t)).toReal) -
      (∑ t ∈ range T, (linearCosts t 0).toReal) ≤
    Real.sqrt 2 * ∑ i, (high i - low i) * Real.sqrt (∑ t ∈ range T, (signal 1 t i)^2) :=
  source_theorem4_32 low high _ _ midpoint linearCosts T (fun t _ => linear_convex t)
    (fun t _ => ⟨⟨fun _ => EReal.coe_ne_bot _,0,_,rfl⟩,fun z _ => ⟨_,linear_legal t z⟩⟩)
    (fun t _ => linear_legal t _) 0 (by simp [low,high])

theorem canonical_rate (T : ℕ) :
    let g := boxResponse low high (level (1/2)) constantCosts canonicalPolicy
    (∑ t ∈ range T, (constantCosts t (boxPath low high (level (1/2)) g t)).toReal) -
      (∑ t ∈ range T, (constantCosts t 0).toReal) ≤
    Real.sqrt 2 * ∑ i, (high i - low i) * Real.sqrt (∑ t ∈ range T, (g t i)^2) := by
  intro g
  refine source_theorem4_32 low high _ g midpoint constantCosts T ?_ (everywhere T)
    (legal_choice T) 0 (by simp [low,high])
  intro t _
  exact (convexExtended_coe_iff (fun _ : Line => (3:ℝ))).mpr (convexOn_const _ convex_univ)

end Tests.OnlineBoxRegretCanary

import BanditRLProof.OnlineOrthantWeights
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
/-!
Orabona v10, Corollary 7.22 on printed page 116.
Auxiliary verification of the norm and orthant hypotheses for finite real powers.
-/

open Finset
open Set
noncomputable section
namespace BanditRL.OnlineLearning.GroupNorm

/-- Finite real power norm in coordinates. Use exponents at least one for the norm law. -/
def powerSize {I : Type*} [Fintype I] (p : ℝ) (x : I → ℝ) : ℝ :=
  (∑ i, |x i| ^ p) ^ (1 / p)

theorem power_piLp {I : Type*} [Fintype I] {p : ℝ} (hp : 1 ≤ p) (x : I → ℝ) :
    powerSize p x = ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  have he : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)
  rw [PiLp.norm_eq_sum (by rw [he]; linarith : 0 < (ENNReal.ofReal p).toReal),he]
  simp only [powerSize,Real.norm_eq_abs]

theorem power_norm :
  ∀ {I : Type*} [Fintype I] {p : ℝ}, 1 ≤ p →
    normLaw (powerSize (I := I) p) ∧ absoluteSymmetry (powerSize (I := I) p) := by
  intro I _ p hp
  let P := ENNReal.ofReal p
  haveI : Fact (1 ≤ P) := ⟨by simpa [P] using ENNReal.ofReal_le_ofReal hp⟩
  let v (x : I → ℝ) := WithLp.toLp P x
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro x
    rw [power_piLp hp]
    exact norm_nonneg (v x)
  · intro x
    rw [power_piLp hp]
    change ‖v x‖ = 0 ↔ x = 0
    rw [norm_eq_zero]
    exact ⟨fun h => congrArg WithLp.ofLp h, fun h => by rw [h]; rfl⟩
  · intro t x
    rw [power_piLp hp,power_piLp hp]
    exact norm_smul t (v x)
  · intro x y
    rw [power_piLp hp,power_piLp hp,power_piLp hp]
    exact norm_add_le (v x) (v y)
  · intro σ s hs x
    unfold powerSize
    simp only [abs_mul,hs,one_mul]
    rw [Equiv.sum_comp σ (fun i => |x i| ^ p)]

theorem power_square {I : Type*} [Fintype I] (p : ℝ) (x : I → ℝ) :
    (powerSize p x)^2 = (∑ i, |x i| ^ p) ^ (2/p) := by
  unfold powerSize
  rw [← Real.rpow_mul_natCast (by positivity)]
  congr 1
  push_cast
  ring

theorem orthant_half {I : Type*} [Fintype I] (p : ℝ) (x : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) :
    squareOrthant (powerSize p) x = powerSize (p/2) x := by
  rw [squareOrthant,power_square,powerSize,show 1 / (p/2) = 2/p by ring]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,← Real.rpow_mul (hx i),
    abs_of_nonneg (hx i)]
  ring_nf

theorem power_orthant :
  ∀ {I : Type*} [Fintype I] {p : ℝ}, 2 ≤ p →
    orthantTriangle (powerSize (I := I) p) := by
  intro I _ p hp x y hx hy
  rw [orthant_half p (x+y) (fun i => add_nonneg (hx i) (hy i)),orthant_half p x hx,
    orthant_half p y hy]
  exact (power_norm (I := I) (p := p/2) (by linarith)).1.2.2.2 x y

end BanditRL.OnlineLearning.GroupNorm

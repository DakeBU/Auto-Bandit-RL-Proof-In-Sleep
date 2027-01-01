import BanditRLProof.OnlineNewtonRegret

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 122, Algorithm 7.6, Equation (7.12) and the bound before Lemma 7.29.
Express the directional quadratic as a scaled outer product and identify its zero directions.
-/

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder

noncomputable section

namespace BanditRL.OnlineLearning.Leader

def onsIncrement {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ℝ) (g : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  μ • rankOneGram g.ofLp

theorem ons_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : ℝ} (hμ : 0 ≤ μ) (g : EuclideanSpace ℝ ι) : (onsIncrement μ g).PosSemidef := by
  exact (rankOneGram_posSemidef g.ofLp).smul hμ

theorem ons_square {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : ℝ} (hμ : 0 ≤ μ) (g z : EuclideanSpace ℝ ι) :
    matrixNorm (onsIncrement μ g) z ^ 2 = μ * (inner ℝ g z)^2 := by
  have hi : inner ℝ g z = g.ofLp ⬝ᵥ z.ofLp :=
    (EuclideanSpace.inner_eq_star_dotProduct g z).trans (by rw [star_trivial,dotProduct_comm])
  rw [semidefinite_square _ (ons_psd hμ g),onsIncrement,smul_mulVec,dotProduct_smul,
    smul_eq_mul,dotProduct_mulVec_eq_quadraticForm,rankOneGram_quadraticForm_eq_sq,hi]
  rfl

theorem ons_zero_direction {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : ℝ} (hμ : 0 < μ) (g z : EuclideanSpace ℝ ι) :
    matrixNorm (onsIncrement μ g) z = 0 ↔ inner ℝ g z = 0 := by
  have h := ons_square hμ.le g z
  constructor
  · intro hz
    rw [hz,zero_pow (by decide : 2 ≠ 0)] at h
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h.symm).resolve_left hμ.ne')
  · intro ho
    rw [ho,zero_pow (by decide : 2 ≠ 0),mul_zero] at h
    exact sq_eq_zero_iff.mp h

theorem ons_model {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : ℝ} (hμ : 0 ≤ μ) (x g z : EuclideanSpace ℝ ι) :
    matrixModel (onsIncrement μ g) x g z =
      inner ℝ g z + μ / 2 * (inner ℝ g (z-x))^2 := by
  rw [matrixModel,semidefinite_reverse _ x z,
    show z.ofLp - x.ofLp = (z-x).ofLp from rfl,ons_square hμ g (z-x)]
  ring

end BanditRL.OnlineLearning.Leader

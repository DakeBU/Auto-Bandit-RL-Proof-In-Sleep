import BanditRLProof.OnlineNewtonPrefix
import BanditRLProof.OnlineLeaderBalance
import BanditRLProof.OnlineConvexMinorant
import BanditRLProof.OnlineConvexExamples
import BanditRLProof.OnlineMirrorBound

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 121, Equation (7.11).
Identify the objective at each decision and prove existence and uniqueness even on unbounded closed convex sets.
-/

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder

noncomputable section

namespace BanditRL.OnlineLearning.Leader

def newtonPenalty {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : ℝ) (z : EuclideanSpace ℝ ι) : ℝ :=
  ρ / 2 * ‖z‖^2

def newtonLoss {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℕ → Matrix ι ι ℝ) (x g : ℕ → EuclideanSpace ℝ ι) (i : ℕ) (z : EuclideanSpace ℝ ι) : ℝ :=
  matrixModel (A i) (x i) (g i) z

theorem newton_obj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) (A : ℕ → Matrix ι ι ℝ) (x g : ℕ → EuclideanSpace ℝ ι)
    (t : ℕ) (z : EuclideanSpace ℝ ι) :
    obj (fun _ => newtonPenalty ρ) (fun i w => (newtonLoss A x g i w : EReal)) t z =
      (newtonPrefix ρ A x g t z : EReal) := by
  simp only [obj,newtonPenalty,newtonLoss,newtonPrefix,EReal.coe_add,sum_cast]

theorem newton_choices {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Set (EuclideanSpace ℝ ι)) (ρ : ℝ)
    (A : ℕ → Matrix ι ι ℝ) (x g : ℕ → EuclideanSpace ℝ ι) (t : ℕ) (z : EuclideanSpace ℝ ι) :
    z ∈ choices V (fun _ => newtonPenalty ρ) (fun i z => (newtonLoss A x g i z : EReal)) t ↔
      z ∈ V ∧ IsMinOn (newtonPrefix ρ A x g t) V z := by
  simp only [choices,Set.mem_setOf_eq,newton_obj,EReal.coe_le_coe_iff]
  rfl

theorem newton_strong {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Set (EuclideanSpace ℝ ι)) (hv : Convex ℝ V) {ρ : ℝ} (hρ : 0 < ρ)
    (A : ℕ → Matrix ι ι ℝ) (x g : ℕ → EuclideanSpace ℝ ι) (T : ℕ)
    (hA : ∀ i < T, (A i).PosSemidef) : StrongConvexOn V ρ (newtonPrefix ρ A x g T) := by
  refine ⟨hv,?_⟩
  intro z hz y hy a b ha hb hab
  rw [newton_prefix_chord hρ A T hA x g z y a b hab,
    show z.ofLp - y.ofLp = (z-y).ofLp from rfl,newton_square hρ A T hA (z-y)]
  simp only [smul_eq_mul]
  have hn := Finset.sum_nonneg (s := range T)
    (f := fun i => matrixNorm (A i) (z-y).ofLp^2) fun i _ => sq_nonneg _
  nlinarith only [mul_nonneg (mul_nonneg ha hb) hn]

theorem newton_argmin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Set (EuclideanSpace ℝ ι)) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ : ℝ} (hρ : 0 < ρ) (A : ℕ → Matrix ι ι ℝ) (x g : ℕ → EuclideanSpace ℝ ι) (T : ℕ)
    (hA : ∀ i < T, (A i).PosSemidef) : ∃! z, z ∈ V ∧ IsMinOn (newtonPrefix ρ A x g T) V z := by
  let F := newtonPrefix ρ A x g T
  have hu := newton_strong univ convex_univ hρ A x g T hA
  have hu' : ConvexOn ℝ univ F := by
    refine ⟨convex_univ,?_⟩
    intro z hz y hy a b ha hb hab
    apply (hu.2 hz hy ha hb hab).trans
    simp only [F,smul_eq_mul]
    exact sub_le_self _ (by positivity)
  have hcont : Continuous F := continuousOn_univ.mp (hu'.continuousOn isOpen_univ)
  refine real_minimum F V ρ hρ (newton_strong V hv hρ A x g T hA)
    (fun r => hc.inter (isClosed_le hcont continuous_const)) ?_
  obtain ⟨z,hz⟩ := hn
  obtain ⟨L,b,he,hl⟩ := affine_support_of_finite_neighborhood _
    ((convexExtended_coe_iff F).mpr hu') z (Filter.Eventually.of_forall fun y => ⟨F y,rfl⟩)
  refine ⟨z,hz,L,fun y _ => ?_⟩
  rw [map_sub]
  linarith only [EReal.coe_eq_coe_iff.mp he,EReal.coe_le_coe_iff.mp (hl y)]

end BanditRL.OnlineLearning.Leader

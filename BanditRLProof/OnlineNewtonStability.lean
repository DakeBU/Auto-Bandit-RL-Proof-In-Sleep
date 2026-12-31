import BanditRLProof.OnlineNewtonPath

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 121, Equation (7.11).
Strengthen a support on the feasible set using the updated norm and charge the step to its inverse.
-/

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder

noncomputable section

namespace BanditRL.OnlineLearning.Leader

theorem norm_support_growth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p F : E → ℝ} {V : Set E} {μ : ℝ}
    (hc : normCurvature p (fun z => (F z : EReal)) V μ)
    {x y : E} (hx : x ∈ V) (hy : y ∈ V) (g : E)
    (hs : ∀ z ∈ V, F x + inner ℝ g (z-x) ≤ F z) :
    F x + inner ℝ g (y-x) + μ/2 * p (y-x)^2 ≤ F y := by
  have hv := hc.2.2.2.2.1
  let d := F y - (F x + inner ℝ g (y-x))
  let c := μ/2 * p (y-x)^2
  have hd : 0 ≤ d := sub_nonneg.mpr (hs y hy)
  by_contra! hf
  have hdc : d < c := by dsimp [d,c]; linarith only [hf]
  have hpos : 0 < c := hd.trans_lt hdc
  let a := (c-d)/(2*c)
  have ha : 0 < a := div_pos (sub_pos.mpr hdc) (by positivity)
  have hb : a < 1 := (div_lt_one (by positivity : 0 < 2*c)).mpr (by linarith)
  have he : a * (2*c) = c-d := div_mul_cancel₀ _ (by positivity)
  have hn : 0 < a * (c * (1-a) - d) :=
    mul_pos ha (by nlinarith only [he,hdc])
  have hu := (curvature_real_iff hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hv).mp hc y hy x hx a ha hb
  simp only [EReal.toReal_coe] at hu
  have h := (hs _ (hv hy hx ha.le (sub_nonneg.mpr hb.le) (by ring))).trans hu
  rw [show a • y + (1-a) • x - x = a • (y-x) by module,real_inner_smul_right] at h
  dsimp only [c,d] at hn
  linarith only [h,hn]

theorem newton_point_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Set (EuclideanSpace ℝ ι)) (ρ : ℝ)
    (A : ℕ → Matrix ι ι ℝ) (x g : ℕ → EuclideanSpace ℝ ι) (T : ℕ)
    (hx : play V (fun _ => newtonPenalty ρ) (fun i z => (newtonLoss A x g i z : EReal)) x T)
    (i : ℕ) (hi : i < T) (y : EuclideanSpace ℝ ι) (hy : y ∈ V) :
    newtonPrefix ρ A x g (i+1) (x i) + inner ℝ (g i) (y-x i) ≤ newtonPrefix ρ A x g (i+1) y := by
  have hm := ((newton_choices V ρ A x g i _).mp (hx i hi)).2 hy
  have hs := matrix_model_support (A i) (x i) (g i) y
  rw [← EReal.coe_add,EReal.coe_le_coe_iff] at hs
  rw [newton_prefix_succ,newton_prefix_succ,add_assoc]
  exact add_le_add hm hs

theorem newton_step_growth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Set (EuclideanSpace ℝ ι)) (hv : Convex ℝ V) {ρ : ℝ} (hρ : 0 < ρ)
    (A : ℕ → Matrix ι ι ℝ) (x g : ℕ → EuclideanSpace ℝ ι) (T : ℕ)
    (hA : ∀ i < T, (A i).PosSemidef) (hx : play V (fun _ => newtonPenalty ρ) (fun i z => (newtonLoss A x g i z : EReal)) x T)
    (i : ℕ) (hi : i < T) (y : EuclideanSpace ℝ ι) (hy : y ∈ V) :
    newtonPrefix ρ A x g (i+1) (x i) + inner ℝ (g i) (y-x i) +
      1/2 * matrixNorm (newtonMatrix ρ A (i+1)) (y-x i)^2 ≤ newtonPrefix ρ A x g (i+1) y := by
  have hc := newton_prefix_curvature hρ A (i+1)
    (fun j hj => hA j (lt_of_le_of_lt (Nat.le_of_lt_succ hj) hi)) x g V hv
  exact norm_support_growth hc (hx i hi).1 hy (g i)
    (newton_point_support V ρ A x g T hx i hi)

theorem newton_stability {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Set (EuclideanSpace ℝ ι)) (hv : Convex ℝ V) {ρ : ℝ} (hρ : 0 < ρ)
    (A : ℕ → Matrix ι ι ℝ) (x g : ℕ → EuclideanSpace ℝ ι) (T : ℕ)
    (hA : ∀ i < T, (A i).PosSemidef) (hx : play V (fun _ => newtonPenalty ρ) (fun i z => (newtonLoss A x g i z : EReal)) x T)
    (i : ℕ) (hi : i < T) (y : EuclideanSpace ℝ ι) (hy : y ∈ V) :
    newtonPrefix ρ A x g i (x i) - newtonPrefix ρ A x g (i+1) y + newtonLoss A x g i (x i) ≤
      1/2 * matrixNorm (newtonMatrix ρ A (i+1))⁻¹ (g i)^2 := by
  have hs := newton_step_growth V hv hρ A x g T hA hx i hi y hy
  have hd := remark_7_27 hρ A (i+1)
    (fun j hj => hA j (lt_of_le_of_lt (Nat.le_of_lt_succ hj) hi))
  have he := dual_penalty hd.1 (g i) (y-x i) (η := 1) (μ := 1)
    (by norm_num) (by norm_num) le_rfl
  rw [hd.2.2,one_smul,inner_neg_right,mul_one,one_pow] at he
  rw [newton_prefix_succ ρ A i x g (x i)] at hs
  rw [show (y-x i).ofLp = y.ofLp - (x i).ofLp from rfl] at he
  unfold newtonLoss
  linarith only [hs,he]

end BanditRL.OnlineLearning.Leader

import BanditRLProof.OnlineKTRate
import BanditRLProof.OnlineKTCoordinate
import BanditRLProof.OnlineCombine

/-!
Orabona v10, Section 13.5, Example 13.12 and the following OCO observation.
Combine the coordinate rule and the Euclidean rule on a shared feedback stream.
The radial estimate uses the separately proved coefficient 5/2 for (13.2).
-/

open BanditRL.OnlineLearning BanditRL.OnlineConvex BanditRL.OnlineLinearization
open BanditRL.OnlineCombine BanditRL.OnlineKT BanditRL.OnlineKTRate
open BanditRL.OnlineMagnitudeDirection
noncomputable section
namespace BanditRL.OnlineMixed
variable {d : ℕ}
local notation "Xv" => EuclideanSpace ℝ (Fin d)

def padded (t : ℕ) (h : Fin t → Xv) (i : ℕ) := if hi : i < t then h ⟨i,hi⟩ else 0

def feedback (g : ℕ → Xv) (i : ℕ) : Xv →L[ℝ] ℝ :=
  InnerProductSpace.toDual ℝ Xv (g i)

def radial (a L : ℝ) : LinearPolicy (E := Xv) :=
  fun t h => play (osd L) (kt a L) (feedback (padded t h)) t

def axes (b M : ℝ) : LinearPolicy (E := Xv) :=
  fun t h => ktVectorPredict b M (padded t h) t

def axisBound (b M : ℝ) (T : ℕ) (u : Xv) :=
  (∑ i, |u i|) * M * Real.sqrt (2 * (T : ℝ) *
    Real.log (1 + Real.exp 1 * ‖u.ofLp‖ * (T : ℝ) / b)) + (d : ℝ) * b * M

theorem radial_run (a L : ℝ) (g : ℕ → Xv) (t : ℕ) :
    linearRun (radial a L) g t = play (osd L) (kt a L) (feedback g) t := by
  unfold linearRun radial
  apply play_prefix
  intro i hi
  simp [feedback,padded,hi]

theorem axes_run (b M : ℝ) (g : ℕ → Xv) (t : ℕ) :
    linearRun (axes b M) g t = ktVectorPredict b M g t := by
  unfold linearRun axes
  apply ktVectorPredict_past
  intro i hi
  simp [padded,hi]

theorem component_rates (a b L M : ℝ) (g : ℕ → Xv) (T : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (hM : 0 < M)
    (hl : ∀ t < T, ‖g t‖ ≤ L) (hm : ∀ t < T, ‖(g t).ofLp‖ ≤ M) (u : Xv) :
    linearCost (radial a L) g u T ≤ guarantee a L T ‖u‖ ∧
    linearCost (axes b M) g u T ≤ axisBound b M T u := by
  let loss := fun t => linearLoss (g t)
  have lip (t) (ht : t < T) (x y : Xv) : |loss t x - loss t y| ≤ L * ‖x-y‖ := by
    rw [show loss t x - loss t y = inner ℝ (g t) (x-y) by rw [inner_sub_right]; rfl,
      ← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hl t ht) (norm_nonneg _))
  have hs (t : ℕ) (x y : Xv) : loss t x + feedback g t (y-x) = loss t y := by
    simp [feedback,InnerProductSpace.toDual_apply_apply,loss,linearLoss,inner_sub_right]
  constructor
  · rw [linearCost,show linearRun (radial a L) g = _ from funext (radial_run a L g)]
    exact (replacement a L ha hL T loss lip).1 (feedback g) (fun t _ y => (hs t _ y).le) u
  · have sup (t) (_ : t < T) : g t ∈ SourceSubdifferential
        (fun x => (loss t x : EReal)) (ktVectorPredict b M g t) := by
      intro y
      rw [← EReal.coe_add,EReal.coe_le_coe_iff]
      exact (hs t _ y).le
    rw [linearCost,show linearRun (axes b M) g = _ from funext (axes_run b M g)]
    exact le_trans (ktVectorPredict_regret b M hb hM loss g T sup hm u).1
      (ktVectorPredict_regret b M hb hM loss g T sup hm u).2

theorem mixed_play (a b L M : ℝ) (g : ℕ → Xv) (t : ℕ) :
    linearRun (pair (radial a L) (axes b M)) g t =
      play (osd L) (kt a L) (feedback g) t + ktVectorPredict b M g t :=
  congrArg₂ (· + ·) (radial_run a L g t) (axes_run b M g t)

/-- Only the sum of predictions must admit the supplied supporting vectors. -/
theorem mixed_regret (a b L M : ℝ) (g : ℕ → Xv) (T : ℕ)
    (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (hM : 0 < M)
    (hl : ∀ t < T, ‖g t‖ ≤ L) (hm : ∀ t < T, ‖(g t).ofLp‖ ≤ M)
    (loss : ℕ → Xv → ℝ)
    (hg : ∀ t < T, g t ∈ SourceSubdifferential (fun y => (loss t y : EReal))
      (linearRun (pair (radial a L) (axes b M)) g t)) (u : Xv) :
    comparatorRegret loss (linearRun (pair (radial a L) (axes b M)) g) u T ≤
      max (L*a) ((d:ℝ)*b*M) + min (guarantee a L T ‖u‖) (axisBound b M T u) := by
  let A := radial (d := d) a L
  let B := axes (d := d) b M
  have e : translated (pair A B) 0 = pair A B := by
    funext t h
    exact add_zero _
  have h := at_shift (pair A B) g T loss 0
  rw [e] at h
  have linear := (h hg u).1.trans_eq (h hg u).2
  rw [sub_zero] at linear
  have h0 := component_rates a b L M g T ha hb hL hM hl hm 0
  have hA : linearCost A g 0 T ≤ L*a := by
    simpa [guarantee,A] using h0.1
  have hB : linearCost B g 0 T ≤ (d:ℝ)*b*M := by
    simpa [axisBound,B] using h0.2
  have hu := component_rates a b L M g T ha hb hL hM hl hm u
  exact linear.trans (((pair_regret A B g T).2 _ (hA.trans (le_max_left _ _))
    (hB.trans (le_max_right _ _)) u).trans (add_le_add le_rfl (min_le_min hu.1 hu.2)))

end BanditRL.OnlineMixed

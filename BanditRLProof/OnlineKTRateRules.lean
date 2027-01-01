import BanditRLProof.OnlineMagnitudeCausal
import BanditRLProof.OnlineKTOCO
import BanditRLProof.OnlineUnboundedOSD
import BanditRLProof.OnlineAdaptiveEnergy
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
Orabona v10, Section 13.4. Use strict-prefix histories from Algorithm 12.3 for
projected subgradient descent on the unit ball and scalar KT. The guarantee here
uses a separately derived coefficient 5/2 for the printed step size.
-/

noncomputable section
namespace BanditRL.OnlineKTRate
open BanditRL.OnlineMagnitudeDirection BanditRL.OnlineLearning BanditRL.OnlineKT
open BanditRL.OnlineSubgradientDescent Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def ball (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    BanditRL.OnlineGradientDescent.Domain E where
  carrier := Metric.closedBall 0 1
  nonempty := ⟨0, by simp⟩
  closed := Metric.isClosed_closedBall
  convex := convex_closedBall _ _

def eta (L : ℝ) (n : ℕ) := Real.sqrt 2 / (2 * L * Real.sqrt ((n : ℝ) + 1))

def linear (g : ℕ → E →L[ℝ] ℝ) (t : ℕ) (x : E) : EReal := (g t x : ℝ)

def osd (L : ℝ) : Direction E := fun t h =>
  let g := fun i => if hi : i < t then h ⟨i,hi⟩ else 0
  ⟨iterate (ball E) (eta L) (linear g) 0 t, by
    simpa [ball] using iterate_mem (ball E) (eta L) (linear g) 0 (by simp [ball]) t⟩

def kt (ε L : ℝ) : Magnitude := fun t h =>
  ktPredict ε L (fun i => if hi : i < t then h ⟨i,hi⟩ else 0) t

def guarantee (ε L : ℝ) (T : ℕ) (r : ℝ) :=
  L * r * (Real.sqrt (Real.log (1 + Real.exp 1 * r * T / ε)) + 5/2) *
    Real.sqrt (2 * (T:ℝ)) + L * ε

open BanditRL.OnlineConvex

theorem direction_eq (L : ℝ) (g : ℕ → E →L[ℝ] ℝ) :
    direction (osd L) g = iterate (ball E) (eta L) (linear g) 0 := by
  funext t
  unfold direction osd
  apply iterate_prefix
  · intros; rfl
  · intro i hi
    funext x
    simp [linear,hi]

omit [FiniteDimensional ℝ E] in
theorem scale_eq (ε L : ℝ) (D : Direction E) (g : ℕ → E →L[ℝ] ℝ) :
    scale D (kt ε L) g = ktPredict ε L (slope D g) := by
  funext t
  apply ktPredict_past
  intro i hi
  simp [hi]

def vec (f : E →L[ℝ] ℝ) : E := (InnerProductSpace.toDual ℝ E).symm f

theorem linear_eq (g : ℕ → E →L[ℝ] ℝ) (t : ℕ) :
    linear g t = fun x => ((inner ℝ (vec (g t)) x + 0 : ℝ) : EReal) := by
  funext x
  simp [linear,vec,InnerProductSpace.toDual_symm_apply]

theorem linear_sub (g : ℕ → E →L[ℝ] ℝ) (t : ℕ) :
    SubdifferentiableOn (ball E) (linear g t) := by
  rw [linear_eq]
  refine ⟨affine_proper _ _, fun x _ => ?_⟩
  rw [affine_subdifferential]
  exact Set.singleton_nonempty _

theorem norm_current (g : ℕ → E →L[ℝ] ℝ) (t : ℕ) (x : E) :
    ‖currentSubgradient (linear g t) x‖ = ‖g t‖ := by
  rw [linear_eq,BanditRL.OnlineUnboundedOSD.currentSubgradient_affine]
  exact (InnerProductSpace.toDual ℝ E).symm.norm_map (g t)

omit [FiniteDimensional ℝ E] in
theorem bound_support {L : ℝ} (hL : 0 < L) (loss : E → ℝ) (x : E) (f : E →L[ℝ] ℝ)
    (hl : ∀ y z, |loss y - loss z| ≤ L * ‖y-z‖)
    (hf : ∀ y, loss x + f (y-x) ≤ loss y) : ‖f‖ ≤ L := by
  apply f.opNorm_le_bound hL.le
  have aux (v : E) : f v ≤ L * ‖v‖ := by
    have a := hf (v+x)
    have b := (le_abs_self _).trans (hl (v+x) x)
    rw [add_sub_cancel_right] at a b
    linarith
  intro y
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨by have h := aux (-y); rw [map_neg,norm_neg] at h; linarith,aux y⟩

omit [FiniteDimensional ℝ E] in
theorem scalar_bound (ε L : ℝ) (hε : 0 < ε) (hL : 0 < L) (D : Direction E)
    (g : ℕ → E →L[ℝ] ℝ) (T : ℕ) (hT : 0 < T) (hb : ∀ t < T, ‖g t‖ ≤ L)
    (r : ℝ) (hr : 0 ≤ r) :
    comparatorRegret (scalarLoss D g) (scale D (kt ε L) g) r T ≤
      r * L * Real.sqrt (2 * (T : ℝ) *
        Real.log (1 + Real.exp 1 * r * (T : ℝ) / ε)) + ε * L := by
  rw [scale_eq]
  have hg : ∀ t < T, slope D g t ∈ SourceSubdifferential
      (fun x => (scalarLoss D g t x : EReal)) (ktPredict ε L (slope D g) t) := by
    intro t _ y
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    let z := ktPredict ε L (slope D g) t
    change slope D g t * z + (y-z) * slope D g t ≤ slope D g t * y
    exact le_of_eq (by ring)
  simpa only [abs_of_nonneg hr] using ktPredict_regret ε L hε hL (scalarLoss D g)
    (slope D g) T hT hg (fun i hi => (slope_bound D g i).trans (hb i hi)) r

end BanditRL.OnlineKTRate

import BanditRLProof.OnlineSquareStep
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Orabona, arXiv 1912.13213v10, Two qualifications to the discussion before (6.2), p. 62. A prescribed radius
can have a unique linear optimum missed by every positive finite step.
-/

open BanditRL.OnlineBregman BanditRL.OnlineLearning.Leader

noncomputable section

namespace BanditRL.OnlineConvex

theorem disk_linear_optimum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x z : E) (hz : ‖z‖ = 1) {W : Set E} (hw : z ∈ W) (hb : ∀ w ∈ W, ‖w‖ ≤ 1) :
    {w | w ∈ W ∧ IsMinOn (fun y => inner ℝ (-z) (y-x)) W w} = {z} := by
  have cost (w : E) (h : w ∈ W) :
      ‖z-w‖^2 ≤ 2*(inner ℝ (-z) (w-x) - inner ℝ (-z) (z-x)) := by
    rw [norm_sub_sq_real,inner_neg_left,inner_neg_left,inner_sub_right,inner_sub_right,
      real_inner_self_eq_norm_sq,hz]
    nlinarith [norm_nonneg w,hb w h]
  ext w
  constructor
  · rintro ⟨h,hmin⟩
    have hi : inner ℝ (-z) (w-x) ≤ inner ℝ (-z) (z-x) := hmin hw
    have he : ‖z-w‖ = 0 := by nlinarith [cost w h]
    exact Set.mem_singleton_iff.mpr (sub_eq_zero.mp (norm_eq_zero.mp he)).symm
  · intro h
    rw [Set.mem_singleton_iff.mp h]
    refine ⟨hw,?_⟩
    intro y hy
    change inner ℝ (-z) (z-x) ≤ inner ℝ (-z) (y-x)
    nlinarith [cost y hy,sq_nonneg ‖z-y‖]

theorem actual_radius {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Set E) (x g z : E) (η : ℝ) (hη : 0 < η)
    (hm : IsMinOn (fun y => inner ℝ g (y-x) + (1/(2*η)) * ‖x-y‖^2) V z) :
    IsMinOn (fun y => inner ℝ g (y-x)) {y | y ∈ V ∧ ‖x-y‖ ≤ ‖x-z‖} z := by
  intro y hy
  have hi := hm hy.1
  change inner ℝ g (z-x) + _ ≤ inner ℝ g (y-x) + _ at hi
  change inner ℝ g (z-x) ≤ inner ℝ g (y-x)
  have hle := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy.2 2)
    (show 0 ≤ 1/(2*η) by positivity)
  linarith only [hi,hle]
theorem radius_failure :
  (¬ Bornology.IsBounded (Set.Ici (0:ℝ))) ∧
  IsMinOn (fun z : ℝ => z) (Set.Ici 0) 0 ∧
  (∃ x g z : EuclideanSpace ℝ (Fin 2),
    let V : Set (EuclideanSpace ℝ (Fin 2)) := {y | ‖y‖ ≤ 1}
    let W := {y | y ∈ V ∧ ‖x-y‖ ≤ 2}
    x ∈ V ∧ g ≠ 0 ∧ ‖x-z‖ < 2 ∧
    {w | w ∈ W ∧ IsMinOn (fun y => inner ℝ g (y-x)) W w} = {z} ∧
    ∀ η : ℝ, 0 < η →
      ¬ IsMinOn (fun y => inner ℝ g (y-x) + (1/(2*η)) * ‖x-y‖^2) V z) ∧
  (∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
     (V : Set E) (x g z : E) (η : ℝ), 0 < η → z ∈ V →
     IsMinOn (fun y => inner ℝ g (y-x) + (1/(2*η)) * ‖x-y‖^2) V z →
     IsMinOn (fun y => inner ℝ g (y-x)) {y | y ∈ V ∧ ‖x-y‖ ≤ ‖x-z‖} z) := by
  refine ⟨?_,?_,?_,fun V x g z η hη _ hm => actual_radius V x g z η hη hm⟩
  · intro h
    obtain ⟨b,hb⟩ := h.bddAbove
    have hi := hb (show |b| + 1 ∈ Set.Ici (0:ℝ) from Set.mem_Ici.mpr (by positivity))
    linarith [le_abs_self b]
  · exact fun _ h => Set.mem_Ici.mp h
  · let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let z : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let V : Set (EuclideanSpace ℝ (Fin 2)) := {y | ‖y‖ ≤ 1}
    have hx : ‖x‖ = 1 := by simp [x]
    have hz : ‖z‖ = 1 := by simp [z]
    have hperp : inner ℝ x z = 0 := by
      simp [x,z,PiLp.inner_apply,Fin.sum_univ_two]
    have hdist : ‖x-z‖ < 2 := by
      have hn := norm_sub_sq_real x z
      rw [hx,hz,hperp] at hn
      nlinarith
    refine ⟨x,-z,z,hx.le,by simp [z],hdist,
      disk_linear_optimum x z hz ⟨hz.le,hdist.le⟩ (fun _ h => h.1),?_⟩
    intro η hη hm
    let u := x - η • (-z)
    have hb : (BanditRL.OnlineKTRate.ball (EuclideanSpace ℝ (Fin 2))).carrier = V :=
      Set.ext fun p => ball_mem p
    have hn : V.Nonempty := ⟨x,hx.le⟩
    have hc : IsClosed V := hb ▸ (BanditRL.OnlineKTRate.ball _).closed
    have hv : Convex ℝ V := hb ▸ (BanditRL.OnlineKTRate.ball _).convex
    have eq := (square_step.2 V hn hc hv x (-z) 0 η hη).2.1
    have near : z ∈ V ∧ ∀ y ∈ V, ‖u-z‖ ≤ ‖u-y‖ := by
      change z ∈ {v | v ∈ V ∧ ∀ y ∈ V, ‖u-v‖ ≤ ‖u-y‖}
      rw [← eq]
      exact ⟨hz.le,by simpa only [zero_add] using hm⟩
    rw [← hb,nearest_iff,ball_projection] at near
    have h1 : u 1 = 1 := by simp [u,x,z]
    have hu : u ≠ 0 := fun h => by simp [h] at h1
    have hpos : 0 < min (1:ℝ) ‖u‖⁻¹ := lt_min zero_lt_one (inv_pos.mpr (norm_pos_iff.mpr hu))
    have he := congrArg (fun y : EuclideanSpace ℝ (Fin 2) => y 1) near
    simp [radialClip,h1,z] at he
    exact hpos.ne he

end BanditRL.OnlineConvex

import BanditRLProof.OnlineNormCurvature
import BanditRLProof.OnlineStrongMonotonicity
import Mathlib.Tactic

open BanditRL.OnlineBregman BanditRL.OnlineLearning.GroupNorm
open Set
noncomputable section
namespace Tests.OnlineNormCurvatureCanary

open BanditRL.OnlineConvex

open BanditRL.OnlineConvex.SupportCarrierExample

theorem norm_ok {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    normLaw (fun z : E => ‖z‖) :=
  ⟨norm_nonneg,fun _ => norm_eq_zero,fun a z => norm_smul a z,norm_add_le⟩

theorem proper_flat {E : Type*} [Zero E] : SourceProper (fun _ : E => (0 : EReal)) :=
  ⟨fun _ => by simp,0,0,by simp⟩

theorem skew_flat :
    normCurvature skewSize (fun _ => (0 : EReal)) univ 0 := by
  apply (curvature_real_iff skew_norm proper_flat le_rfl _ convex_univ).mpr
  · simp
  · intro x _
    change (0 : EReal) < ⊤
    simp

theorem no_negative :
    ¬ normCurvature (fun x : ℝ => ‖x‖) (fun _ => (0 : EReal)) univ (-1) := by
  intro h
  exact (by norm_num : ¬ (0:ℝ) ≤ -1) h.2.2.1

theorem empty_carrier :
    normCurvature (fun x : ℝ => ‖x‖) (fun _ => (0 : EReal)) ∅ 9 := by
  apply (curvature_ambient_iff _ _ _).mpr
  exact ⟨proper_flat,by norm_num,empty_subset _,convex_empty,by simp⟩

theorem nonconvex_support :
    ¬ normCurvature (fun x : Plane => ‖x‖) objective supported 2 := by
  intro h
  have hh := (curvature_supported_iff norm_ok carrier_and_convexity.1 (by norm_num : (0:ℝ) ≤ 2)).mp h
  exact support_carrier.2.2.2.2 hh.1

end Tests.OnlineNormCurvatureCanary

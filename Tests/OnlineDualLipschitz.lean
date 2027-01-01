import BanditRLProof.OnlineDualLipschitz
import Mathlib.Analysis.InnerProductSpace.PiL2

open BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineConvex

namespace Tests.OnlineDualLipschitzCanary

theorem empty_interior :
    let f := extendedIndicator ({0} : Set ℝ)
    ∀ x ∈ interior (effectiveDomain f), ∀ g ∈ SourceSubdifferential f x,
      dualSize (fun x => ‖x‖) g ≤ 0 := by
  intro f
  have hp : normLaw (fun x : ℝ => ‖x‖) :=
    ⟨norm_nonneg,fun _ => norm_eq_zero,fun a x => norm_smul a x,norm_add_le⟩
  have hf : SourceProper f := (sourceProper_indicator_iff _).mpr (Set.singleton_nonempty _)
  have hc : IsConvexExtended f := (convex_indicator_iff _).mpr (convex_singleton _)
  apply (dual_lipschitz hp f hf hc 0 le_rfl).mp
  simp [f,effectiveDomain_indicator]

theorem negative_constant :
    let E := EuclideanSpace ℝ (Fin 0)
    let f := extendedIndicator (Set.univ : Set E)
    let V := interior (effectiveDomain f)
    SourceProper f ∧ IsConvexExtended f ∧
    (∀ x ∈ V, ∃ a : ℝ, f x = (a:EReal)) ∧
    (∀ x ∈ V, ∀ y ∈ V, |(f x).toReal - (f y).toReal| ≤ (-1) * ‖x-y‖) ∧
    ¬ (∀ x ∈ V, ∀ g ∈ SourceSubdifferential f x, dualSize (fun z => ‖z‖) g ≤ -1) := by
  intro E f V
  refine ⟨(sourceProper_indicator_iff _).mpr Set.univ_nonempty,
    (convex_indicator_iff _).mpr convex_univ,?_,?_,?_⟩
  · exact fun x _ => ⟨0,by simp [f,extendedIndicator]⟩
  · intro x _ y _
    simp [Subsingleton.elim y x]
  · intro h
    have hz : (0:E) ∈ V := by simp [V,f,effectiveDomain_indicator]
    have hg : (0:E) ∈ SourceSubdifferential f 0 := by
      intro y
      simp [f,extendedIndicator]
    have h0 := h 0 hz 0 hg
    rw [euclidean_dual,norm_zero] at h0
    norm_num at h0

end Tests.OnlineDualLipschitzCanary

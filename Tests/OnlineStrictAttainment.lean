import BanditRLProof.OnlineStrictAttainment
import BanditRLProof.OnlineMirrorUpdate

open BanditRL.OnlineBregman
open BanditRL.OnlineLearning.Leader
open BanditRL.OnlineConvex

namespace Tests.OnlineStrictAttainmentCanary

theorem empty_sphere_case :
    let f := restrictedPenalty ({0} : Set ℝ) (fun _ => (0:ℝ))
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Metric.sphere (0:ℝ) 1, y ∈ effectiveDomain f →
      (f 0).toReal + δ ≤ (f y).toReal := by
  intro f
  have he : effectiveDomain f = {0} := restricted_domain _ _
  apply sphere_gap
  · refine ⟨?_,0,0,restricted_eq _ _ rfl⟩
    intro y
    by_cases h : y = 0 <;> simp [f,restrictedPenalty,extendedIndicator,h]
  · intro r
    by_cases h : 0 ≤ r
    · have eq : {y | f y ≤ (r:EReal)} = {0} := by
        ext y
        by_cases h' : y = 0 <;> simp [f,restrictedPenalty,extendedIndicator,h',h]
      rw [eq]
      exact isClosed_singleton
    · have eq : {y | f y ≤ (r:EReal)} = ∅ := by
        ext y
        by_cases h' : y = 0 <;> simp [f,restrictedPenalty,extendedIndicator,h',h]
      rw [eq]
      exact isClosed_empty
  · rw [he]
    refine ⟨convex_singleton _,?_⟩
    intro y hy z hz hne
    exact (hne ((Set.mem_singleton_iff.mp hy).trans (Set.mem_singleton_iff.mp hz).symm)).elim
  · rw [he]
    exact rfl
  · intro y _
    by_cases h : y = 0 <;> simp [f,restrictedPenalty,extendedIndicator,h]

theorem unbounded_constraint (f : ℝ → EReal) (hf : SourceProper f) (hc : SourceClosed f)
    (hs : StrictConvexOn ℝ (effectiveDomain f) (fun y => (f y).toReal))
    (hx : 0 ∈ effectiveDomain f) (hm : IsMinOn f Set.univ 0) (hy : 1 ∈ effectiveDomain f) :
    ∃ z ∈ Set.Ici 1, IsMinOn f (Set.Ici 1) z :=
  constrained_attainment hf hc hs hx hm isClosed_Ici ⟨1,Set.mem_Ici.mpr le_rfl,hy⟩

end Tests.OnlineStrictAttainmentCanary

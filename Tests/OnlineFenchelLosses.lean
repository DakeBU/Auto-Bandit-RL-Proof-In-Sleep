import BanditRLProof.OnlineFenchelLosses

open BanditRL.OnlineConvex

namespace Tests.OnlineFenchelLossesCanary

theorem zero_linear :
    let f : ℝ → EReal := fun x => inner ℝ (0:ℝ) x
    fenchelConjugate f 0 = 0 ∧ fenchelConjugate f 1 = ⊤ := by
  exact ⟨(linear_conjugate (0:ℝ) 0).1 rfl,(linear_conjugate (0:ℝ) 1).2 one_ne_zero⟩

theorem hinge_endpoints :
    let f : ℝ → EReal := fun x => (max (1 - inner ℝ (1:ℝ) x) 0 : ℝ)
    fenchelConjugate f (-1) = -1 ∧ fenchelConjugate f 0 = 0 ∧
      fenchelConjugate f 1 = ⊤ ∧ fenchelConjugate f (-2) = ⊤ := by
  intro f
  have h := hinge_conjugate (1:ℝ) one_ne_zero
  refine ⟨?_,?_,(h 1).2 ?_,(h (-2)).2 ?_⟩
  · simpa [f] using ((h (-1)).1 (-1) (by simp) le_rfl (by norm_num)).1
  · simpa [f] using ((h 0).1 0 (by simp) (by norm_num) le_rfl).1
  · rintro ⟨a,he,_,ha⟩
    simp at he
    linarith
  · rintro ⟨a,he,ha,_⟩
    simp at he
    linarith

theorem hinge_off_line :
    let z : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let u : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let f : EuclideanSpace ℝ (Fin 2) → EReal := fun x => (max (1 - inner ℝ z x) 0 : ℝ)
    fenchelConjugate f u = ⊤ := by
  intro z u f
  have hz : z ≠ 0 := by
    intro h
    have he := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
    change (1:ℝ) = 0 at he
    exact one_ne_zero he
  apply (hinge_conjugate z hz u).2
  rintro ⟨a,he,_,_⟩
  have h := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) he
  change (1:ℝ) = a * 0 at h
  simp at h

end Tests.OnlineFenchelLossesCanary

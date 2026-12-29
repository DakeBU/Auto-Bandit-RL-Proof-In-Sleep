import BanditRLProof.OnlineFenchelRadial
import Mathlib.Analysis.InnerProductSpace.PiL2

open BanditRL.OnlineConvex

namespace Tests.OnlineFenchelRadialCanary

theorem even_top (u : ℝ) :
    fenchelConjugate (fun x : ℝ => (fun _ : ℝ => (⊤:EReal)) ‖x‖) u = ⊥ := by
  rw [radial_conjugate (fun _ => ⊤) (fun _ => top_ne_bot) (fun _ => rfl),fenchel_of_top]

theorem radial_singleton :
    let E := EuclideanSpace ℝ (Fin 0)
    let f : ℝ → EReal := fun t => (((|t| - 1)^2 : ℝ) : EReal)
    (∀ t, f t ≠ ⊥) ∧ (∀ t, f t = f (-t)) ∧
      fenchelConjugate (fun x : E => f ‖x‖) 0 = -1 ∧ fenchelConjugate f 0 = 0 := by
  intro E f
  refine ⟨fun t => EReal.coe_ne_bot _,fun t => by simp [f],?_,?_⟩
  · have hz (x : E) : ‖x‖ = 0 := norm_eq_zero.mpr (Subsingleton.elim _ _)
    simp [fenchelConjugate,hz,f]
  · apply le_antisymm
    · rw [← EReal.coe_zero,fenchel_cap]
      intro x
      rw [inner_zero_left,sub_zero]
      exact EReal.coe_le_coe_iff.mpr (sq_nonneg _)
    · refine le_trans ?_ (le_iSup (fun x => (inner ℝ (0:ℝ) x : EReal) - f x) 1)
      have h1 : f 1 = 0 := by
        unfold f
        rw [abs_one,sub_self,pow_two,mul_zero,EReal.coe_zero]
      rw [inner_zero_left,h1,EReal.coe_zero,sub_zero]

end Tests.OnlineFenchelRadialCanary

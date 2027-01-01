import BanditRLProof.OnlineFenchelNorm

open BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineConvex

namespace Tests.OnlineFenchelNormCanary

theorem scalar_ball :
    let f := fun x : ℝ => (‖x‖ : EReal)
    fenchelConjugate f (-1) = 0 ∧ fenchelConjugate f 1 = 0 ∧
      fenchelConjugate f 2 = ⊤ := by
  intro f
  have hp : normLaw (fun x : ℝ => ‖x‖) :=
    ⟨norm_nonneg,fun _ => norm_eq_zero,fun a x => norm_smul a x,norm_add_le⟩
  unfold f
  rw [norm_conjugate hp,norm_conjugate hp,norm_conjugate hp]
  rw [euclidean_dual (-1:ℝ),euclidean_dual (1:ℝ),euclidean_dual (2:ℝ)]
  norm_num [Real.norm_eq_abs]

theorem zero_square {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : E → ℝ} (hp : normLaw p) :
    fenchelConjugate (fun x => ((p x ^ 2 / 2 : ℝ) : EReal)) 0 = 0 := by
  rw [squared_norm_conjugate hp,((dual_norm_law hp).2.1 0).mpr rfl]
  norm_num

theorem doubled_size :
    fenchelConjugate (fun x : ℝ => (((2 * ‖x‖) ^ 2 / 2 : ℝ) : EReal)) 4 = ((2:ℝ) : EReal) := by
  let p : ℝ → ℝ := fun x => 2 * ‖x‖
  have hp : normLaw p := by
    refine ⟨fun x => by unfold p; positivity,?_,?_,?_⟩
    · simp [p]
    · intro a x
      unfold p
      rw [norm_smul,Real.norm_eq_abs]
      ring
    · intro x y
      unfold p
      linarith [norm_add_le x y]
  have val : dualSize p 4 = 2 := by
    obtain ⟨⟨v,hv,he⟩,_,hb⟩ := dual_bounds hp 4
    have hpair (x : ℝ) : inner ℝ (4:ℝ) x = 4 * x := RCLike.inner_apply' _ _
    have h := hb (1/2)
    rw [hpair] at he h
    simp only [p,Real.norm_eq_abs] at hv h
    norm_num at h
    change 2 ≤ dualSize p 4 at h
    linarith [le_abs_self v]
  change fenchelConjugate (fun x => ((p x ^ 2 / 2 : ℝ) : EReal)) 4 = ((2:ℝ) : EReal)
  rw [squared_norm_conjugate hp,val]
  norm_num

end Tests.OnlineFenchelNormCanary

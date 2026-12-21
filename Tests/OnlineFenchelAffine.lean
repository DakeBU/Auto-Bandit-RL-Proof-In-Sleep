import BanditRLProof.OnlineFenchelAffine

open BanditRL.OnlineConvex

namespace Tests.OnlineFenchelAffineCanary

theorem infinite_affine (u g : ℝ) :
    let h := fun x : ℝ => ((2:ℝ):EReal) * (⊥:EReal) + ((3:ℝ):EReal) + (inner ℝ g x:EReal)
    fenchelConjugate h u = ⊤ := by
  intro h
  unfold h
  rw [affine_conjugate (fun _ : ℝ => ⊥) 2 3 (by norm_num),
    fenchel_of_bottom (fun _ : ℝ => ⊥) 0 rfl,EReal.coe_mul_top_of_pos (by norm_num),
    EReal.top_sub_coe]

theorem order_extremes (f : ℝ → EReal) (u : ℝ) :
    fenchelConjugate (fun _ => ⊤) u ≤ fenchelConjugate f u ∧
    fenchelConjugate f u ≤ fenchelConjugate (fun _ => ⊥) u :=
  ⟨conjugate_antitone f _ (fun _ => le_top) u,
    conjugate_antitone _ f (fun _ => bot_le) u⟩

end Tests.OnlineFenchelAffineCanary

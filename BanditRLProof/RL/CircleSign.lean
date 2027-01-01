import BanditRLProof.RL.CircleGeometry

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
A centered binary score gives the derivative of each sign probability.
-/

open Finset
noncomputable section
namespace BanditRLProof.RL.AngularLower

def scoreJump (u v : ℝ) (b : Bool) : ℝ :=
  if b then v/(1+u) else -v/(1-u)

theorem sign_chance_pos (u : ℝ) (hu : |u| ≤ 1/2) (b : Bool) : 0 < BanditRLProof.FixedRegression.signMass u b := by
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  cases b <;> simp only [BanditRLProof.FixedRegression.signMass, Bool.false_eq_true, if_false, if_true] <;> linarith

theorem sign_chance_law (u : ℝ) :
    BanditRLProof.FixedRegression.signMass u true + BanditRLProof.FixedRegression.signMass u false = 1 ∧ BanditRLProof.FixedRegression.signMass u true - BanditRLProof.FixedRegression.signMass u false = u := by
  simp only [BanditRLProof.FixedRegression.signMass, Bool.false_eq_true, if_false, if_true]
  constructor <;> ring

theorem jump_center (u v s : ℝ) (hu : |u| ≤ 1/2) :
    BanditRLProof.FixedRegression.signMass u true * (s + scoreJump u v true) +
      BanditRLProof.FixedRegression.signMass u false * (s + scoreJump u v false) = s := by
  simpa [BanditRLProof.FixedRegression.signMass,scoreJump,neg_div, sub_eq_add_neg] using binary_center u s v hu

theorem weighted_chance_derivative (p f : ℝ → ℝ) (x s v : ℝ) (b : Bool)
    (hp : HasDerivAt p (p x * s) x) (hf : HasDerivAt f v x) (hu : |f x| ≤ 1/2) :
    HasDerivAt (fun z => p z * BanditRLProof.FixedRegression.signMass (f z) b)
      ((p x * BanditRLProof.FixedRegression.signMass (f x) b) * (s + scoreJump (f x) v b)) x := by
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  have h₁ : 0 < 1 + f x := by linarith
  have h₂ : 0 < 1 - f x := by linarith
  cases b
  · convert hp.mul ((hf.const_sub 1).div_const 2) using 1
    simp only [BanditRLProof.FixedRegression.signMass,scoreJump,Bool.false_eq_true,if_false]
    field_simp
  · convert hp.mul ((hf.const_add 1).div_const 2) using 1
    simp only [BanditRLProof.FixedRegression.signMass,scoreJump,if_true]
    field_simp

end BanditRLProof.RL.AngularLower

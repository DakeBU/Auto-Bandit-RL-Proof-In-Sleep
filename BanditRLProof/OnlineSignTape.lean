import BanditRLProof.OnlineCombine
import BanditRLProof.OnlineFairSign
import Mathlib.Tactic
import BanditRLProof.OnlineFairWalk

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.1 and Remark 5.2, pp. 50–51.
A deterministic policy reads only earlier vectors. For a fixed direction, flipping the current sign keeps that decision unchanged.
-/

open Finset BanditRL.OnlineBetting BanditRL.OnlineLinearization BanditRL.OnlineCombine
noncomputable section
namespace BanditRL.OnlineLower

def signTape {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z : E) (L : ℝ) {n : ℕ} (w : Fin n → Bool) (t : ℕ) : E :=
  if h : t < n then (L * signedOutcome (w ⟨t,h⟩)) • z else 0

theorem cube_attains_mean (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    ∃ w, cubeMean n f ≤ f w := by
  obtain ⟨w,_,hw⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨w,?_⟩
  unfold cubeMean
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ ∑ _ : Fin n → Bool, f w := Finset.sum_le_sum hw
    _ = _ := by simp [mul_comm]

theorem cube_prefix_cancels (n : ℕ) (i : Fin (n+1)) (f : (Fin (n+1) → Bool) → ℝ)
    (hp : ∀ w w', (∀ j < i, w j = w' j) → f w = f w') :
    cubeMean (n+1) (fun w => signedOutcome (w i) * f w) = 0 := by
  rw [cube_split n i]
  have he (w : Fin n → Bool) :
      f (Fin.insertNth (α := fun _ => Bool) i true w) =
        f (Fin.insertNth (α := fun _ => Bool) i false w) := by
    apply hp
    intro j hj
    rw [Fin.insertNth_apply_below hj,Fin.insertNth_apply_below hj]
  simp [he,cubeMean,signedOutcome]

theorem sign_tape_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (z : E) (L : ℝ) (hz : ‖z‖ = 1) (hL : 0 ≤ L) (n : ℕ) (w : Fin n → Bool) (t : ℕ) (ht : t < n) :
    ‖signTape z L w t‖ = L := by
  rw [signTape,dif_pos ht,norm_smul,hz,Real.norm_eq_abs,abs_mul,abs_of_nonneg hL]
  cases w ⟨t,ht⟩ <;> simp [signedOutcome]

theorem sign_run_prior {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : LinearPolicy (E := E)) (z : E) (L : ℝ) (n : ℕ) (i : Fin n)
    (w w' : Fin n → Bool) (hp : ∀ j < i, w j = w' j) :
    linearRun A (signTape z L w) i.val = linearRun A (signTape z L w') i.val := by
  unfold linearRun
  apply congrArg (A i.val)
  funext j
  have h : j.val < n := lt_trans j.isLt i.isLt
  rw [signTape,signTape,dif_pos h,dif_pos h,hp ⟨j.val,h⟩ j.isLt]

end BanditRL.OnlineLower

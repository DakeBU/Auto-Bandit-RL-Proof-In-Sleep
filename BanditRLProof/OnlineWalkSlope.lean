import BanditRLProof.OnlineSignCube

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.1 and Appendix A.14, pp. 50–51.
Evaluate the central difference of the absolute value at lattice sums. Adding and deleting a fair sign have separate mean identities.
-/

open Finset BanditRL.OnlineBetting
noncomputable section
namespace BanditRL.OnlineLower

def walkAbs (n : ℕ) : ℝ :=
  cubeMean n (fun w => |walkSum w|)

def walkSlope (z : ℝ) : ℝ :=
  (|z+1|-|z-1|)/2

theorem walk_slope_lattice (z : ℤ) :
    (z:ℝ) * walkSlope (z:ℝ) = |(z:ℝ)| := by
  rcases lt_trichotomy z 0 with h|h|h
  · have hv : (z:ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    unfold walkSlope
    rw [abs_of_nonpos (by linarith : (z:ℝ)+1 ≤ 0),
      abs_of_nonpos (by linarith : (z:ℝ)-1 ≤ 0),abs_of_nonpos (by linarith : (z:ℝ) ≤ 0)]
    ring
  · subst z; simp
  · have hv : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
    unfold walkSlope
    rw [abs_of_nonneg (by linarith : 0 ≤ (z:ℝ)+1),
      abs_of_nonneg (by linarith : 0 ≤ (z:ℝ)-1),abs_of_nonneg (by linarith : 0 ≤ (z:ℝ))]
    ring

theorem walk_slope_identity (b : Bool) (s : ℝ) :
    signedOutcome b * walkSlope s = (|s+1|+|s-1|)/2 - |s-signedOutcome b| := by
  cases b <;> simp [signedOutcome,walkSlope] <;> ring

theorem walk_absolute_step (n : ℕ) :
    walkAbs (n+1) = cubeMean n (fun w => (|walkSum w+1|+|walkSum w-1|)/2) := by
  rw [walkAbs,cube_split n 0]
  simp_rw [walk_insert]
  simp [signedOutcome,sub_eq_add_neg]

theorem walk_absolute_remove (n : ℕ) (i : Fin (n+1)) :
    cubeMean (n+1) (fun w => |walkSum w - signedOutcome (w i)|) = walkAbs n := by
  rw [cube_split n i,walkAbs]
  simp_rw [walk_insert,Fin.insertNth_apply_same,add_sub_cancel_right]
  congr 1
  funext w
  ring

end BanditRL.OnlineLower

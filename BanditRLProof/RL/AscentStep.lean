import BanditRLProof.RL.GradientSmooth

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, p. 116.
Use the lower half of the shared smooth remainder estimate. Arbitrary directions permit a signed step. A positive modulus gives the reciprocal-step gain in Lemma 9.8.
-/

open Finset
open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineConvex

noncomputable section
namespace BanditRLProof.PolicyGradient

theorem direction_lower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {J : E → ℝ} {β : ℝ}
    (hb : 0 ≤ β) (hs : gradientSmooth J β) (x g : E) (η : ℝ) :
    J x + η * inner ℝ (gradient J x) g - β * η^2 / 2 * ‖g‖^2 ≤ J (x + η • g) := by
  have hp : normLaw (fun z : E => ‖z‖) :=
    ⟨norm_nonneg, fun _ => norm_eq_zero, fun a u => norm_smul a u, norm_add_le⟩
  have h := (abs_le.mp (smooth_remainder hp ((smooth_equiv hb).mp hs)
    x (x + η • g) (fun _ _ => Set.mem_univ _))).1
  rw [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs, ← inner_gradient_left (hs.1 x)] at h
  linarith only [h]

theorem ascent_gain {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {J : E → ℝ} {β : ℝ}
    (hb : 0 ≤ β) (hs : gradientSmooth J β) (x : E) (η : ℝ) :
    J x + η * ‖gradient J x‖^2 - β * η^2 / 2 * ‖gradient J x‖^2 ≤
      J (x + η • gradient J x) := by
  simpa only [real_inner_self_eq_norm_sq] using direction_lower hb hs x (gradient J x) η

theorem reciprocal_gain {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] {J : E → ℝ} {β : ℝ}
    (hb : 0 < β) (hs : gradientSmooth J β) (x : E) :
    J x + 1/(2*β) * ‖gradient J x‖^2 ≤ J (x + (1/β) • gradient J x) := by
  refine le_trans ?_ (ascent_gain hb.le hs x (1/β))
  apply le_of_eq
  field_simp
  ring

end BanditRLProof.PolicyGradient

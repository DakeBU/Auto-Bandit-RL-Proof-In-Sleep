import BanditRLProof.OnlineScalarCharge

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, p. 93.
Attain the exact value on an arbitrary norm ball, including zero radius.
-/

open BanditRL.OnlineLearning.GroupNorm

noncomputable section

namespace BanditRL.OnlineConvex

theorem charge_ball_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : E → ℝ} (hp : normLaw p) (g : E)
    (a c : ℝ) (ha : 0 < a) (v : E) (hv : p v ≤ c / a) :
    inner ℝ g v - a / 2 * p v ^ 2 ≤ (dualSize p g ^ 2 - max (dualSize p g - c) 0 ^ 2) / (2 * a) := by
  have hi := (le_abs_self (inner ℝ g v)).trans ((dual_bounds hp g).2.2 v)
  exact (sub_le_sub hi (le_refl (a / 2 * p v ^ 2))).trans
    ((charge_peak_le _ a c ha (p v) hv).trans_eq (charge_peak_eq _ a c ha))

theorem charge_ball_greatest {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : E → ℝ} (hp : normLaw p) (g : E)
    (a c : ℝ) (ha : 0 < a) (hc : 0 ≤ c) :
    IsGreatest ((fun v : E => inner ℝ g v - a / 2 * p v ^ 2) '' {v | p v ≤ c / a})
      ((dualSize p g ^ 2 - max (dualSize p g - c) 0 ^ 2) / (2 * a)) := by
  obtain ⟨⟨u, hu, he⟩, hb, _⟩ := dual_bounds hp g
  let r := min (dualSize p g) c / a
  have hr : 0 ≤ r := div_nonneg (le_min hb hc) ha.le
  have hpv : p (r • u) ≤ r := by
    rw [hp.2.2.1, abs_of_nonneg hr]
    exact mul_le_of_le_one_right hr hu
  have hv : p (r • u) ≤ c / a :=
    hpv.trans (div_le_div_of_nonneg_right (min_le_right _ _) ha.le)
  refine ⟨⟨r • u, hv, ?_⟩, ?_⟩
  · apply le_antisymm (charge_ball_le hp g a c ha _ hv)
    change _ ≤ inner ℝ g (r • u) - a / 2 * p (r • u) ^ 2
    rw [← charge_peak_eq (dualSize p g) a c ha, real_inner_smul_right, he, mul_comm r (dualSize p g)]
    exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hp.1 _) hpv 2) (by positivity))
  · rintro _ ⟨v, hv', rfl⟩
    exact charge_ball_le hp g a c ha v hv'

theorem charge_zero_ball {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : E → ℝ} (hp : normLaw p) (g : E)
    (a : ℝ) :
    ((fun v : E => inner ℝ g v - a / 2 * p v ^ 2) '' {v | p v ≤ 0}) = {0} := by
  have zero := (hp.2.1 0).2 rfl
  have ball : {v | p v ≤ 0} = ({0} : Set E) := by
    ext v
    exact ⟨fun hv => (hp.2.1 v).1 (le_antisymm hv (hp.1 v)),
      fun hv => by rw [Set.mem_singleton_iff] at hv; subst v; exact zero.le⟩
  simp [ball, zero]

end BanditRL.OnlineConvex

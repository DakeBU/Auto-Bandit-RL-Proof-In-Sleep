import BanditRLProof.OnlineChargeBall

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, p. 93.
Compute the truncated dual penalty and apply it to a bounded displacement.
-/

open BanditRL.OnlineLearning.GroupNorm

noncomputable section

namespace BanditRL.OnlineConvex

theorem truncated_dual_penalty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : E → ℝ} (hp : normLaw p) (g : E)
    (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    sSup ((fun v : E => inner ℝ g v - a / 2 * p v ^ 2) '' {v | p v ≤ c / a}) =
      (dualSize p g ^ 2 - max (dualSize p g - c) 0 ^ 2) / (2 * a) ∧
    (dualSize p g ^ 2 - max (dualSize p g - c) 0 ^ 2) / (2 * a) ≤
      dualSize p g / (2 * a) * min (dualSize p g) (2 * c) := by
  exact ⟨(charge_ball_greatest hp g a c ha hc.le).csSup_eq,
    charge_peak_bound _ _ _ ha⟩

theorem prediction_charge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : E → ℝ} (hp : normLaw p) (g : E)
    (h v : E) (η μ D : ℝ) (hη : 0 < η) (hm : 0 < μ)
    (hv : p v ≤ η / μ * dualSize p h) (hD : μ / 2 * p v ^ 2 ≤ D) :
    inner ℝ g v - 1 / η * D ≤
      η * (dualSize p g ^ 2 - max (dualSize p g - dualSize p h) 0 ^ 2) / (2 * μ) ∧
    η * (dualSize p g ^ 2 - max (dualSize p g - dualSize p h) 0 ^ 2) / (2 * μ) ≤
      η * dualSize p g * min (dualSize p g) (2 * dualSize p h) / (2 * μ) := by
  have ha : 0 < μ / η := div_pos hm hη
  have hv' : p v ≤ dualSize p h / (μ / η) := by
    convert hv using 1
    field_simp
  constructor
  · calc
      _ ≤ inner ℝ g v - μ / η / 2 * p v ^ 2 := by
        apply sub_le_sub le_rfl
        calc
          _ = 1 / η * (μ / 2 * p v ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)
      _ ≤ _ := (charge_ball_le hp g (μ / η) _ ha v hv').trans_eq (by field_simp)
  · calc
      _ = (dualSize p g ^ 2 - max (dualSize p g - dualSize p h) 0 ^ 2) / (2 * (μ / η)) := by
        field_simp
      _ ≤ _ := (charge_peak_bound _ _ _ ha).trans_eq (by field_simp)

end BanditRL.OnlineConvex

import BanditRLProof.OnlineHorizonTilt

/-!
Independent scalar comparison inspired by Orabona, arXiv 1912.13213v10, pp. 56–59.
A policy for a fixed horizon with no comparator in the action.
-/

open Filter Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine
open scoped Topology
noncomputable section
namespace BanditRL.OnlineLower

def tunedRate (n : ℕ) (U L ε : ℝ) : ℝ :=
  ε + U*L*Real.sqrt n / Real.sqrt (Real.log n) *
    (Real.log n - Real.log (Real.log n)/2 + Real.log (2*U*L/ε) - 1)

theorem tuned_bound (n : ℕ) (hn : 1 < n) (U L ε : ℝ) (hU : 0 < U) (hL : 0 < L) (he : 0 < ε) :
    ε + U/horizonTilt n L *
      (n*((horizonTilt n L*L)^2/2) + Real.log (2*U/(ε*horizonTilt n L)) - 1) =
    tunedRate n U L ε := by
  rw [horizon_discount n hn L hL, horizon_charge n hn U L ε hU hL he]
  unfold horizonTilt tunedRate
  rw [div_div_eq_mul_div]
  ring

theorem horizon_guarantee (n : ℕ) (hn : 1 < n) (L ε : ℝ) (hL : 0 < L) (he : 0 < ε) :
    let A := tiltPair L ε (horizonTilt n L)
    (∀ (g : ℕ → ℝ) (t : ℕ), (∀ i < t, ‖g i‖ ≤ L) → linearCost A g 0 t ≤ ε) ∧
      ∀ (g : ℕ → ℝ), (∀ i < n, ‖g i‖ ≤ L) → ∀ (u : ℝ), u ≠ 0 →
        linearCost A g u n ≤ tunedRate n |u| L ε := by
  dsimp only
  refine ⟨fun g t hg => tilt_safe L ε _ hL he.le g t hg, ?_⟩
  intro g hg u hu
  rw [← tuned_bound n hn |u| L ε (abs_pos.mpr hu) hL he]
  exact tilt_regret L ε _ hL he (horizon_tilt_pos n hn L hL) g n hg u hu

theorem tuned_ratio (n : ℕ) (hn : 1 < n) (U L ε : ℝ) (hU : 0 < U) (hL : 0 < L) :
    tunedRate n U L ε / (U*L*Real.sqrt (n*Real.log n)) =
      1 + ε/(U*L*Real.sqrt (n*Real.log n)) -
        Real.log (Real.log n)/Real.log n/2 + (Real.log (2*U*L/ε) - 1)/Real.log n := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_pos hn'
  have hp : (0:ℝ) < n := zero_lt_one.trans hn'
  unfold tunedRate
  rw [Real.sqrt_mul hp.le]
  have hsq : Real.log n = Real.sqrt (Real.log n) ^ 2 := (Real.sq_sqrt hl.le).symm
  have hs : 0 < Real.sqrt (Real.log n) := by positivity
  generalize Real.log (Real.log n) = x
  generalize Real.sqrt (Real.log n) = r at hsq hs ⊢
  rw [hsq]
  field_simp
  ring

end BanditRL.OnlineLower

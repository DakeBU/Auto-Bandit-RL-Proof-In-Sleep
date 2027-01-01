import BanditRLProof.RL.ToleranceLog

/-!
Agarwal et al., June 27, 2026. Corollary 8.7, p. 100. A sufficient positive estimation
tolerance at any prescribed positive policy gap.
-/

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- Squared policy accuracy divided by the constant and dimensional factors, capped at one. -/
def targetScale (H d : ℕ) (α : ℝ) : ℝ :=
  min 1 (α^2 / (81 * d * (H:ℝ)^3))

/-- A positive statistical tolerance computed from the desired policy accuracy and norm budgets. -/
def targetTolerance (H d : ℕ) (B C α : ℝ) : ℝ :=
  let x := targetScale H d α
  Real.sqrt (x / (3 * rankLog H d B C x))

theorem target_tolerance :
  ∀ (H d : ℕ) (B C α : ℝ), 0 < H → 0 < d → 1 ≤ B → 1 ≤ C → 0 < α →
    let ε := targetTolerance H d B C α
    0 < ε ∧ 9 * (ε * Real.sqrt ((d:ℝ) * (H:ℝ)^3 * rankLog H d B C ε)) ≤ α := by
  intro H d B C α hh hd hb hc ha ε
  let x := targetScale H d α
  let l := rankLog H d B C x
  have hx : 0 < x := by unfold x targetScale; positivity
  have heh := tolerance_log H d B C x hh hd hb hc hx (min_le_left _ _)
  have he : 0 < ε := heh.1
  have hl : 1 ≤ l := (rank_scale H d B C x hh hd hb hc hx).2.1
  have hl' := zero_lt_one.trans_le hl
  have he2 : ε^2 = x / (3*l) := Real.sq_sqrt (by positivity)
  have hj : 1 ≤ rankLog H d B C ε := (rank_scale H d B C ε hh hd hb hc he).2.1
  have hj' := zero_lt_one.trans_le hj
  have hcap : x * (81 * d * (H:ℝ)^3) ≤ α^2 :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨he,le_of_sq_le_sq ?_ ha.le⟩
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),he2]
  calc
    _ ≤ 9^2 * (x / (3*l) * ((d:ℝ)*H^3 * (3*l))) := by
      have hle : rankLog H d B C ε ≤ 3*l := heh.2
      gcongr
    _ = x * (81 * d * (H:ℝ)^3) := by field_simp; ring
    _ ≤ _ := hcap

end BanditRLProof.RL.BellmanRank

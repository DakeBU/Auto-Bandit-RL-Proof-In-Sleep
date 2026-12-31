import BanditRLProof.OnlineKnownPenalty

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, pp. 117–118, with the absolute value subdifferential on p. 18.
Find the absolute value subgradient that balances the score in every branch.
-/

open Finset BanditRL.OnlineConvex BanditRL.OnlineRisk

noncomputable section

namespace BanditRL.OnlineLearning.Leader

def softThreshold (a b θ : ℝ) : ℝ :=
  -(Real.sign θ * max (|θ| - b) 0) / a

theorem threshold_middle {a b θ : ℝ} (hb : 0 ≤ b) (h : |θ| ≤ b) :
    softThreshold a b θ = 0 ∧
    (-θ / b) ∈ SourceSubdifferential (fun y : ℝ => ((|y| : ℝ) : EReal)) 0 ∧
    a * softThreshold a b θ + b * (-θ / b) + θ = 0 := by
  have hx : softThreshold a b θ = 0 := by
    simp [softThreshold,max_eq_right (sub_nonpos.mpr h)]
  refine ⟨hx, ?_⟩
  rw [abs_subgradient_zero,hx,Set.mem_Icc]
  rcases hb.eq_or_lt with rfl|hp
  · have hθ : θ = 0 := abs_nonpos_iff.mp h
    norm_num [hθ]
  · have ht := abs_le.mp h
    constructor
    · constructor
      · apply (le_div_iff₀ hp).mpr
        linarith
      · apply (div_le_iff₀ hp).mpr
        linarith
    · field_simp
      ring

theorem threshold_right {a b θ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (h : b < θ) :
    softThreshold a b θ = -(θ - b) / a ∧
    (-1:ℝ) ∈ SourceSubdifferential (fun y : ℝ => ((|y| : ℝ) : EReal)) (softThreshold a b θ) ∧
    a * softThreshold a b θ + b * (-1) + θ = 0 := by
  have ht : 0 < θ := hb.trans_lt h
  have e : softThreshold a b θ = -(θ-b) / a := by
    simp [softThreshold,Real.sign_of_pos ht,abs_of_pos ht,max_eq_left (sub_nonneg.mpr h.le)]
  have hx : softThreshold a b θ < 0 := by
    rw [e]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr h)) ha
  refine ⟨e, ?_, ?_⟩
  · rw [abs_subgradient_negative _ hx]
    exact Set.mem_singleton _
  · rw [e]
    field_simp
    ring

theorem threshold_left {a b θ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (h : θ < -b) :
    softThreshold a b θ = -(θ + b) / a ∧
    (1:ℝ) ∈ SourceSubdifferential (fun y : ℝ => ((|y| : ℝ) : EReal)) (softThreshold a b θ) ∧
    a * softThreshold a b θ + b * 1 + θ = 0 := by
  have ht : θ < 0 := by linarith
  have e : softThreshold a b θ = -(θ+b) / a := by
    rw [softThreshold,Real.sign_of_neg ht,abs_of_neg ht,max_eq_left (by linarith : 0 ≤ -θ-b)]
    ring
  have hx : 0 < softThreshold a b θ := by
    rw [e]
    exact div_pos (by linarith) ha
  refine ⟨e, ?_, ?_⟩
  · rw [abs_subgradient_positive _ hx]
    exact Set.mem_singleton _
  · rw [e]
    field_simp
    ring

theorem threshold_stationary {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (θ : ℝ) :
    ∃ v ∈ SourceSubdifferential (fun y : ℝ => ((|y| : ℝ) : EReal)) (softThreshold a b θ),
      a * softThreshold a b θ + b * v + θ = 0 := by
  rcases lt_or_ge θ (-b) with hl|hl
  · exact ⟨1,(threshold_left ha hb hl).2⟩
  rcases lt_or_ge b θ with hr|hr
  · exact ⟨-1,(threshold_right ha hb hr).2⟩
  obtain ⟨hz,hv,he⟩ := threshold_middle (a:=a) hb (abs_le.mpr ⟨hl,hr⟩)
  exact ⟨-θ/b,hz.symm ▸ hv,he⟩

end BanditRL.OnlineLearning.Leader

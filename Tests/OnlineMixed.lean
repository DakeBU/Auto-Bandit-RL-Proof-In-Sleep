import BanditRLProof.OnlineMixed
open BanditRL.OnlineLearning BanditRL.OnlineConvex BanditRL.OnlineLinearization
open BanditRL.OnlineCombine BanditRL.OnlineKT BanditRL.OnlineKTRate
open BanditRL.OnlineMagnitudeDirection BanditRL.OnlineMixed
noncomputable section
namespace Tests.MixedCheck
variable {d : ℕ}
local notation "Xv" => EuclideanSpace ℝ (Fin d)

theorem first_response (a b L M : ℝ) (g : ℕ → Xv) (i : Fin d) :
    linearRun (pair (radial a L) (axes b M)) g 0 = 0 ∧
    linearRun (pair (radial a L) (axes b M)) g 1 i = -g 0 i / (2*M) * b := by
  have hz : direction (osd L) (feedback g) 0 = 0 := by
    rw [direction_eq]
    rfl
  have hsc : scale (osd L) (kt a L) (feedback g) 1 = 0 := by
    simp [scale,kt,ktPredict,ktPrefix,BanditRL.OnlineMagnitudeDirection.slope,hz]
  constructor
  · rw [mixed_play,play,hz,smul_zero,zero_add]
    ext j
    rw [ktVectorPredict_update]
    simp
  · rw [mixed_play,play,hsc,zero_smul,zero_add,ktVectorPredict_update]
    have h0 : ktVectorPredict b M g 0 i = 0 := by rw [ktVectorPredict_update]; simp
    norm_num [h0]

theorem matched_fees (g : ℕ → EuclideanSpace ℝ (Fin 4)) (T : ℕ)
    (hL : ∀ t < T, ‖g t‖ ≤ 2) (hM : ∀ t < T, ‖(g t).ofLp‖ ≤ 1)
    (loss : ℕ → EuclideanSpace ℝ (Fin 4) → ℝ)
    (h : ∀ t < T, g t ∈ SourceSubdifferential (fun y => (loss t y : EReal))
      (linearRun (pair (radial (1/2) 2) (axes (1/4) 1)) g t)) :
    comparatorRegret loss (linearRun (pair (radial (1/2) 2) (axes (1/4) 1)) g) 0 T ≤ 2 := by
  have e := mixed_regret (1/2) (1/4) 2 1 g T (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hL hM loss h 0
  norm_num [axisBound,guarantee] at e
  exact e

#print axioms first_response
#print axioms matched_fees
end Tests.MixedCheck

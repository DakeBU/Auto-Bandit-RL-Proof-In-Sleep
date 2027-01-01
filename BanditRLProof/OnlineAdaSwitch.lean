import BanditRLProof.OnlineAdaHedge
/-!
Orabona v10, Remark 7.17 and Algorithm 7.3, printed pp. 112–115.
A deterministic two-round illustration comparing two AdaHedge parameters under a shared upper bound.
-/

open Set Finset BanditRL.OnlineGamma BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRL.OnlineEntropy.KLBoundary

/-- Charge the first action initially, then repeat or switch the charged action. -/
def switchCost (b : Bool) (i : ℕ) (j : Fin 2) : ℝ :=
  if i = 0 ∨ b = false then (if j = 0 then 1 else 0) else (if j = 0 then 0 else 1)

/-- Total mixed loss over the first two decisions. -/
def twoCost (b : Bool) (α : ℝ) :=
  ∑ i ∈ range 2, ∑ j, switchCost b i j * adaPlay α (switchCost b) i j

theorem shared_bound :
  ∀ (α : ℝ), 0 < α → Real.log 2 ≤ α^2 → α^2 ≤ 2 * Real.log 2 →
    ∀ (g : ℕ → Fin 2 → ℝ) (T : ℕ) (u : Fin 2 → ℝ), u ∈ nonnegativeMassSimplex 2 1 →
      (∑ i ∈ range T, ∑ j, g i j * (adaPlay α g i j - u j)) ≤
        2 * Real.sqrt ((4 + 2 * Real.log 2) * ∑ i ∈ range T, ‖g i‖^2) := by
  intro α ha hl hu g T u h
  have hb := (ada_bounds α g T ha u h).2
  have hB : entropy u + Real.log 2 ≤ α^2 := by
    linarith [(entropy_range u h).2]
  have h1 : (entropy u + Real.log 2) / α^2 ≤ 1 :=
    (div_le_one (by positivity : 0 < α^2)).mpr hB
  have hr : (4 + α^2) * (∑ i ∈ range T, ‖g i‖^2) ≤
      (4 + 2 * Real.log 2) * (∑ i ∈ range T, ‖g i‖^2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine hb.trans ?_
  push_cast
  exact mul_le_mul (by linarith) (Real.sqrt_le_sqrt hr) (Real.sqrt_nonneg _) (by norm_num)

theorem first_charge (b : Bool) :
    mixCharge 0 (0 : Fin 2 → ℝ) (switchCost b 0) = 1/2 := by
  have hz : (univ : Finset (Fin 2)).sup' univ_nonempty (0 : Fin 2 → ℝ) = 0 := by
    simp
  have ht : univ.sup' univ_nonempty ((0 : Fin 2 → ℝ) - switchCost b 0) = 0 := by
    refine le_antisymm (sup'_le _ _ fun i _ => ?_) ?_
    · simp [switchCost]
      split <;> norm_num
    · refine le_trans ?_ (le_sup' (s := univ) ((0 : Fin 2 → ℝ) - switchCost b 0)
        (mem_univ (1 : Fin 2)))
      norm_num [switchCost]
  rw [mixCharge,if_pos rfl,hz,ht,Fin.sum_univ_two]
  norm_num [switchCost,mixPoint]

theorem switch_response :
  ∀ (b : Bool) (α : ℝ), 0 < α →
    adaPlay α (switchCost b) 1 0 = 1 / (1 + Real.exp (2 * α^2)) := by
  intro b α ha
  have hl : adaScale α (switchCost b) 1 = 1/2 / α^2 := by
    rw [adaScale,adaScale,adaScore,first_charge,zero_add]
  have hz : 1/2 / α^2 ≠ 0 := by positivity
  have he : (-1:ℝ) / (1/2 / α^2) = -(2 * α^2) := by field_simp
  rw [adaPlay,hl,mixPoint,if_neg hz,softmaxProbability,softmaxDenominator,Fin.sum_univ_two]
  norm_num [adaScore,switchCost,he,Real.exp_neg]
  field_simp

theorem two_cost_formula (b : Bool) (α : ℝ) (ha : 0 < α) :
    let p := 1 / (1 + Real.exp (2 * α^2))
    twoCost b α = 1/2 + if b then 1-p else p := by
  intro p
  have h0 : ∀ j, adaPlay α (switchCost b) 0 j = 1/2 := by
    intro j
    norm_num [adaPlay,mixPoint,adaScale]
  have h1 : adaPlay α (switchCost b) 1 0 = p := switch_response b α ha
  have he := (mix_mass (adaScale α (switchCost b) 1) (adaScore (switchCost b) 1)).1.2
  rw [Fin.sum_univ_two] at he
  change adaPlay α (switchCost b) 1 0 + adaPlay α (switchCost b) 1 1 = 1 at he
  have h2 : adaPlay α (switchCost b) 1 1 = 1-p := by linarith
  rw [twoCost,sum_range_succ,sum_range_succ,sum_range_zero,Fin.sum_univ_two,Fin.sum_univ_two,
    h0,h0,h1,h2]
  cases b <;> norm_num [switchCost]

theorem cost_reversal :
  let a := Real.sqrt (Real.log 2)
  let c := Real.sqrt (2 * Real.log 2)
  twoCost false a = 7/10 ∧ twoCost false c = 19/34 ∧
    twoCost true a = 13/10 ∧ twoCost true c = 49/34 ∧
    twoCost false c < twoCost false a ∧ twoCost true a < twoCost true c := by
  intro a c
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha : 0 < a := Real.sqrt_pos.mpr hl
  have hc : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have ea : Real.exp (2 * a^2) = 4 := by
    rw [show a^2 = Real.log 2 from Real.sq_sqrt hl.le,two_mul,Real.exp_add,
      Real.exp_log (by norm_num)]
    norm_num
  have ec : Real.exp (2 * c^2) = 16 := by
    rw [show c^2 = 2 * Real.log 2 from Real.sq_sqrt (by positivity),two_mul,Real.exp_add,
      two_mul,Real.exp_add,Real.exp_log (by norm_num)]
    norm_num
  norm_num [two_cost_formula _ a ha,two_cost_formula _ c hc,ea,ec]

end BanditRL.OnlineEntropy.KLBoundary

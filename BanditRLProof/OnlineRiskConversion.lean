import BanditRLProof.OnlineRiskDeviation
import BanditRLProof.OnlineMartingaleTails

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 3.10, printed pp. 27–29, PDF pp. 39–41.
Apply opposite tails to the learner and one fixed minimizer. The conclusion concerns mean population risk and uses explicit measurability assumptions.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineLearning

noncomputable section
namespace BanditRL.OnlineRisk

variable {Ω D V : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace V]

theorem unit_threshold (P : Measure Ω) [IsProbabilityMeasure P]
    {T : ℕ} (hT : 0 < T) (F : Filtration (Fin (T+1)) mΩ) (M : Fin (T+1) → Ω → ℝ)
    (hm : Martingale M F P) (hd : ∀ i : Fin T, ∀ᵐ ω ∂P, |M i.succ ω - M i.castSucc ω| ≤ 1)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    let r := (T : ℝ) * Real.sqrt (2 * Real.log (2/δ) / T)
    P.real {ω | r ≤ M (Fin.last T) ω - M 0 ω} ≤ δ/2 ∧
    P.real {ω | r ≤ M 0 ω - M (Fin.last T) ω} ≤ δ/2 := by
  intro r
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have hp : 0 < 2 / δ := by positivity
  have hl : 0 ≤ Real.log (2/δ) := Real.log_nonneg ((le_div_iff₀ hδ).mpr (by linarith))
  have hn : 0 ≤ 2 * Real.log (2/δ) / T := by positivity
  have hr : 0 ≤ r := by unfold r; positivity
  have h := OnlineDeviation.theorem_3_9 P F M hm 1 (by norm_num) (by simpa using hd) hT r hr
  have e : -r ^ 2 / (2 * (1 : ℝ)^2 * T) = -Real.log (2/δ) := by
    unfold r
    rw [mul_pow, Real.sq_sqrt hn]
    field_simp
  have he : Real.exp (-r ^ 2 / (2 * (1 : ℝ)^2 * T)) = δ / 2 := by
    rw [e, Real.exp_neg, Real.exp_log hp, inv_div]
  push_cast at h
  rw [he] at h
  exact h

omit mΩ [MeasurableSpace V] in
theorem budget_comparison (ρ : Measure D) (f : V → D → ℝ)
    (Z : ℕ → Ω → D) (X : ℕ → Ω → V) (u : V) (T : ℕ) (hT : 0 < T)
    (ω : Ω) (R q : ℝ)
    (hr : comparatorRegret (fun t v => f v (Z t ω)) (fun t => X t ω) u T ≤ R)
    (hp : deviation ρ f Z X T ω ≤ T * q)
    (hc : -deviation ρ f Z (fun _ _ => u) T ω ≤ T * q) :
    (∑ t ∈ range T, population ρ f (X t ω)) / (T : ℝ) ≤ population ρ f u + R/T + 2*q := by
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  unfold comparatorRegret at hr
  simp only [deviation, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hp hc
  apply (div_le_iff₀ ht).mpr
  rw [add_mul, add_mul, div_mul_cancel₀ _ ht.ne']
  linarith

theorem theorem_3_10 (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Measure D) [IsProbabilityMeasure ρ]
    (f : V → D → ℝ) (hf : Measurable (Function.uncurry f))
    (hb : ∀ v z, f v z ∈ Set.Icc (0 : ℝ) 1)
    {T : ℕ} (Z : ℕ → Ω → D) (hz : ∀ t < T, Measurable (Z t))
    (hi : iIndepFun (fun i : Fin T => Z i.val) P)
    (hl : ∀ t < T, P.map (Z t) = ρ) (X : ℕ → Ω → V)
    (hx : ∀ t < T, ∃ a : (Fin t → D) → V, Measurable a ∧ ∀ ω, X t ω = a (observationPast Z t ω))
    (hT : 0 < T) (R : V → ℕ → ℝ)
    (hr : ∀ (ω : Ω) (u : V),
      comparatorRegret (fun t v => f v (Z t ω)) (fun t => X t ω) u T ≤ R u T)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hmin : ∃ v : V, ∀ u : V, population ρ f v + R v T / T ≤ population ρ f u + R u T / T) :
    ∃ v : V, (∀ u : V, population ρ f v + R v T / T ≤ population ρ f u + R u T / T) ∧
      1 - δ ≤ P.real {ω | (∑ t ∈ range T, population ρ f (X t ω)) / (T : ℝ) ≤
        population ρ f v + R v T / T + 2 * Real.sqrt (2 * Real.log (2/δ) / T)} := by
  obtain ⟨u, hu⟩ := hmin
  refine ⟨u, hu, ?_⟩
  let C := fun (_ : ℕ) (_ : Ω) => u
  let M := fun i : Fin (T+1) => deviation ρ f Z X i.val
  let N := fun i : Fin (T+1) => deviation ρ f Z C i.val
  let q := Real.sqrt (2 * Real.log (2/δ) / T)
  obtain ⟨F, _, h0, hm, hd⟩ := deviation_law P ρ f hf hb Z hz hi hl X hx
  obtain ⟨G, _, h0', hn, hd'⟩ := deviation_law P ρ f hf hb Z hz hi hl C
    (fun t _ => ⟨fun _ => u, measurable_const, fun _ => rfl⟩)
  have up := (unit_threshold P hT F M hm
    (fun i => Filter.Eventually.of_forall (hd i)) δ hδ hδ1).1
  have low := (unit_threshold P hT G N hn
    (fun i => Filter.Eventually.of_forall (hd' i)) δ hδ hδ1).2
  let A := {ω | (T : ℝ) * q ≤ M (Fin.last T) ω - M 0 ω}
  let B := {ω | (T : ℝ) * q ≤ N 0 ω - N (Fin.last T) ω}
  have hM (i) : Measurable (M i) :=
    ((hm.stronglyMeasurable i).mono (F.le i)).measurable
  have hN (i) : Measurable (N i) :=
    ((hn.stronglyMeasurable i).mono (G.le i)).measurable
  have good : MeasurableSet (A ∪ B) :=
    (measurableSet_le measurable_const ((hM _).sub (hM _))).union
      (measurableSet_le measurable_const ((hN _).sub (hN _)))
  have bad : P.real (A ∪ B) ≤ δ := by
    calc
      _ ≤ P.real A + P.real B := measureReal_union_le _ _
      _ ≤ δ/2 + δ/2 := add_le_add up low
      _ = δ := by ring
  have ok : 1 - δ ≤ P.real (A ∪ B)ᶜ := by
    rw [probReal_compl_eq_one_sub good]
    exact sub_le_sub_left bad _
  refine ok.trans (measureReal_mono ?_)
  intro ω hω
  have a : ¬ (T : ℝ) * q ≤ M (Fin.last T) ω - M 0 ω := fun e => hω (Or.inl e)
  have b : ¬ (T : ℝ) * q ≤ N 0 ω - N (Fin.last T) ω := fun e => hω (Or.inr e)
  have e0 : M 0 = fun _ => 0 := h0
  have e0' : N 0 = fun _ => 0 := h0'
  rw [e0, sub_zero] at a
  rw [e0', zero_sub] at b
  exact budget_comparison ρ f Z X u T hT ω (R u T) q (hr ω u)
    (le_of_not_ge a) (le_of_not_ge b)

end BanditRL.OnlineRisk

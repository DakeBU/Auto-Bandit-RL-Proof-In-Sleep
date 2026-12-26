import BanditRLProof.OnlineEmpiricalRisk

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 3.17, printed pp. 31–32, PDF pp. 43–44.
Fix the candidates before validation. Each measurable loss section gives a two-sided deviation bound. Take a finite union before choosing a minimizer.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineTraining BanditRL.OnlineSampling

noncomputable section
namespace BanditRL.OnlineRisk

theorem fixed_tail {Ω D V : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Measure D) [IsProbabilityMeasure ρ]
    (f : V → D → ℝ) (hf : ∀ x, Measurable (f x)) (hb : ∀ x z, f x z ∈ Set.Icc (0 : ℝ) 1)
    {T : ℕ} (Z : ℕ → Ω → D) (hz : ∀ t < T, Measurable (Z t))
    (hi : iIndepFun (fun i : Fin T => Z i.val) P) (hl : ∀ t < T, P.map (Z t) = ρ)
    (hT : 0 < T) (x : V) (ε : ℝ) (he : 0 ≤ ε) :
    P.real {ω | ε / 2 < |population ρ f x - sampleRisk f (observationPast Z T ω) x|} ≤
      2 * Real.exp (-ε^2 * T / 8) := by
  let g := fun (_ : Unit) z => f x z
  let C := fun (_ : ℕ) (_ : Ω) => ()
  let M := fun i : Fin (T+1) => deviation ρ g Z C i.val
  have hg : Measurable (Function.uncurry g) := (hf x).comp measurable_snd
  obtain ⟨F, _, h0, hm, hd⟩ := deviation_law P ρ g hg (fun _ => hb x) Z hz hi hl C
    (fun _ _ => ⟨fun _ => (), measurable_const, fun _ => rfl⟩)
  let a := (T : ℝ) * (ε/2)
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have ha : 0 ≤ a := by unfold a; positivity
  have h := OnlineDeviation.theorem_3_9 P F M hm 1 (by norm_num) (fun i => Eventually.of_forall fun ω => by simpa using hd i ω) hT a ha
  have e : -a^2 / (2 * (1:ℝ)^2 * T) = -ε^2 * T / 8 := by
    unfold a
    field_simp
    ring
  push_cast at h
  rw [e] at h
  let A := {ω | a ≤ M (Fin.last T) ω - M 0 ω}
  let B := {ω | a ≤ M 0 ω - M (Fin.last T) ω}
  have last (ω : Ω) : M (Fin.last T) ω =
      (T : ℝ) * (population ρ f x - sampleRisk f (observationPast Z T ω) x) := by
    change (∑ j ∈ range T, (population ρ f x - f x (Z j ω))) =
      (T : ℝ) * (population ρ f x - (∑ i : Fin T, f x (Z i.val ω)) / T)
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, Finset.sum_range (fun i => f x (Z i ω))]
    field_simp
  refine le_trans (b := P.real (A ∪ B)) (measureReal_mono ?_) ?_
  · intro ω hw
    change ε / 2 < |population ρ f x - sampleRisk f (observationPast Z T ω) x| at hw
    have init : M 0 ω = 0 := congrFun h0 ω
    rcases lt_abs.mp hw with hu | hu
    · left
      change a ≤ M (Fin.last T) ω - M 0 ω
      rw [last, init, sub_zero]
      exact mul_le_mul_of_nonneg_left hu.le ht.le
    · right
      change a ≤ M 0 ω - M (Fin.last T) ω
      rw [last, init, zero_sub, ← mul_neg]
      apply mul_le_mul_of_nonneg_left _ ht.le
      linarith
  · apply (measureReal_union_le A B).trans
    rw [two_mul]
    exact add_le_add h.1 h.2

theorem uniform_tail {Ω D V : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Measure D) [IsProbabilityMeasure ρ]
    (f : V → D → ℝ) (hf : ∀ x, Measurable (f x)) (hb : ∀ x z, f x z ∈ Set.Icc (0 : ℝ) 1)
    {T : ℕ} (Z : ℕ → Ω → D) (hz : ∀ t < T, Measurable (Z t))
    (hi : iIndepFun (fun i : Fin T => Z i.val) P) (hl : ∀ t < T, P.map (Z t) = ρ)
    (hT : 0 < T) (S : Finset V) (ε : ℝ) (he : 0 ≤ ε) :
    let B := {ω | ∃ x ∈ S, ε / 2 < |population ρ f x - sampleRisk f (observationPast Z T ω) x|}
    MeasurableSet B ∧ P.real B ≤ 2 * S.card * Real.exp (-ε^2 * T / 8) := by
  intro B
  let A := fun x => {ω | ε / 2 < |population ρ f x - sampleRisk f (observationPast Z T ω) x|}
  have eq : B = ⋃ x ∈ S, A x := by
    ext ω
    simp [B, A]
  rw [eq]
  constructor
  · exact MeasurableSet.biUnion S.countable_toSet fun x _ =>
      measurableSet_lt measurable_const (measurable_const.sub (sample_measurable f hf Z hz x)).abs
  · calc
      _ ≤ ∑ x ∈ S, P.real (A x) := measureReal_biUnion_finset_le S A
      _ ≤ ∑ _x ∈ S, 2 * Real.exp (-ε^2 * T / 8) :=
        sum_le_sum fun x _ => fixed_tail P ρ f hf hb Z hz hi hl hT x ε he
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

end BanditRL.OnlineRisk

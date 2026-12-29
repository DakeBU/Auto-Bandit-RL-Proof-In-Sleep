import BanditRLProof.OnlineEmpiricalWinner

/-!
Francesco Orabona, arXiv 1912.13213v10, Definition 3.16 and an application of Theorem 3.17, printed pp. 29–32, PDF pp. 41–44.
Invert the validation radius for a sufficient positive budget. Apply Theorem 3.17 to a product sample.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineTraining BanditRL.OnlineSampling

noncomputable section
namespace BanditRL.OnlineRisk

def finiteSampleBudget (n : ℕ) (ε δ : ℝ) : ℕ :=
  max 1 ⌈8 * Real.log (2 * n / δ) / ε^2⌉₊

theorem sufficient_budget {n : ℕ} (hn : 0 < n) (ε δ : ℝ) (he : 0 < ε) (hd : 0 < δ) (hlt : δ < 1)
    (T : ℕ) (ht : finiteSampleBudget n ε δ ≤ T) :
    0 < T ∧ 2 * Real.sqrt (2 * Real.log (2 * n / δ) / T) ≤ ε := by
  have hT : 1 ≤ T := (le_max_left _ _).trans ht
  have ht' : (0:ℝ) < T := by exact_mod_cast hT
  have c : 8 * Real.log (2 * n / δ) / ε^2 ≤ (T:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans ht))
  have h := (div_le_iff₀ (by positivity : 0 < ε^2)).mp c
  have ha : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 ≤ Real.log (2 * n / δ) :=
    Real.log_nonneg ((le_div_iff₀ hd).mpr (by linarith))
  have hx : 0 ≤ 2 * Real.log (2 * n / δ) / T := by positivity
  refine ⟨hT, (sq_le_sq₀ (by positivity) he.le).mp ?_⟩
  rw [mul_pow, Real.sq_sqrt hx, ← mul_div_assoc, div_le_iff₀ ht']
  linarith

theorem validation_product {D V : Type*} [MeasurableSpace D]
    (ρ : Measure D) [IsProbabilityMeasure ρ] (f : V → D → ℝ) (hf : ∀ x, Measurable (f x))
    (hb : ∀ x z, f x z ∈ Set.Icc (0 : ℝ) 1) (T : ℕ) (ht : 0 < T) (S : Finset V) (sne : S.Nonempty)
    (δ : ℝ) (hd : 0 < δ) (hlt : δ < 1) :
    let ε := 2 * Real.sqrt (2 * Real.log (2 * S.card / δ) / T)
    ∃ E : Set (Fin T → D), MeasurableSet E ∧
      1 - δ ≤ (Measure.pi (fun _ : Fin T => ρ)).real E ∧
      ∀ z ∈ E, ∀ y ∈ S, (∀ x ∈ S, sampleRisk f z y ≤ sampleRisk f z x) →
        population ρ f y ≤ S.inf' sne (population ρ f) + ε := by
  let P := Measure.pi (fun _ : Fin T => ρ)
  let Z := fun i (z : Fin T → D) => if h : i < T then z ⟨i,h⟩ else z ⟨0,ht⟩
  have e (i) (hi : i < T) : Z i = fun z => z ⟨i,hi⟩ := by
    funext z
    simp [Z,hi]
  have m (i) (hi : i < T) : Measurable (Z i) := by
    rw [e i hi]
    exact measurable_pi_apply _
  have ind : iIndepFun (fun i : Fin T => Z i.val) P := by
    rw [show (fun i : Fin T => Z i.val) = fun i z => z i from funext fun i => e i.val i.isLt]
    exact iIndepFun_pi (μ := fun _ : Fin T => ρ) (X := fun _ => id) (fun _ => aemeasurable_id)
  have law (i) (hi : i < T) : P.map (Z i) = ρ := by
    rw [e i hi]
    exact (measurePreserving_eval (fun _ : Fin T => ρ) ⟨i,hi⟩).map_eq
  obtain ⟨E,hm,hp,hE⟩ := theorem_3_17 P ρ f hf hb Z m ind law ht S sne δ hd hlt
  refine ⟨E,hm,hp,fun z hz => ?_⟩
  have a : observationPast Z T z = z := by
    ext i
    exact congrFun (e i.val i.isLt) z
  simpa only [a] using (hE z hz).2

end BanditRL.OnlineRisk

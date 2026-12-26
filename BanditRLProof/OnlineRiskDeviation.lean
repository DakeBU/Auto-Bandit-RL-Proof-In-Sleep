import BanditRLProof.OnlineConditionalRisk

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 3.10, printed pp. 27–29, PDF pp. 39–41.
For measurable predictions from strict histories and a jointly measurable unit loss, each cumulative population-minus-observed deviation is a martingale.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineLearning

noncomputable section
namespace BanditRL.OnlineRisk

variable {Ω D V : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace V]

def deviation (ρ : Measure D) (f : V → D → ℝ) (Z : ℕ → Ω → D) (X : ℕ → Ω → V)
    (t : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ range t, (population ρ f (X j ω) - f (X j ω) (Z j ω))

theorem unit_loss_difference (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Measure D) [IsProbabilityMeasure ρ]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (f : V → D → ℝ) (hf : Measurable (Function.uncurry f))
    (hb : ∀ v z, f v z ∈ Set.Icc (0 : ℝ) 1)
    (U : Ω → V) (Y : Ω → D) (hu : Measurable[m] U) (hy : Measurable[mΩ] Y)
    (hl : @Measure.map Ω D mΩ _ Y P = ρ) (hi : Indep m (MeasurableSpace.comap Y inferInstance) P) :
    let A := fun ω => population ρ f (U ω) - f (U ω) (Y ω)
    Integrable A P ∧ (∀ ω, |A ω| ≤ 1) ∧ P[A | m] =ᵐ[P] fun _ => 0 := by
  letI : MeasurableSpace Ω := mΩ
  intro A
  have hU : Measurable[mΩ] U := hu.mono hm le_rfl
  have hL : Measurable (fun ω => f (U ω) (Y ω)) := hf.comp (hU.prodMk hy)
  have hI : Integrable (fun ω => f (U ω) (Y ω)) P := by
    apply Integrable.of_bound hL.aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb _ _).1]
      exact (hb _ _).2
  have hpop : StronglyMeasurable (population ρ f) := hf.stronglyMeasurable.integral_prod_right
  have hN : Integrable (fun ω => population ρ f (U ω)) P :=
    (OnlineToBatch.independent_query f hf U Y hU hy hl
      (indep_of_indep_of_le_left hi hu.comap_le) hI).1
  refine ⟨hN.sub hI, fun ω => ?_, ?_⟩
  · have hx : Integrable (f (U ω)) ρ := by
      have h : Measurable (f (U ω)) := hf.comp (measurable_const.prodMk measurable_id)
      apply Integrable.of_bound h.aestronglyMeasurable 1
      exact Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hb _ _).1]
        exact (hb _ _).2
    have h0 : 0 ≤ population ρ f (U ω) := integral_nonneg fun z => (hb _ _).1
    have h1 : population ρ f (U ω) ≤ 1 := by
      simpa [population] using integral_mono hx (integrable_const (1 : ℝ))
        (show f (U ω) ≤ fun _ => (1 : ℝ) from fun z => (hb _ _).2)
    dsimp [A]
    rw [abs_le]
    constructor <;> linarith [(hb (U ω) (Y ω)).1,(hb (U ω) (Y ω)).2]
  · refine (condExp_sub hN hI m).trans ?_
    rw [condExp_of_stronglyMeasurable (f := fun ω => population ρ f (U ω)) hm
      (hpop.comp_measurable hu) hN]
    filter_upwards [conditional_query P ρ m hm f hf hb U Y hu hy hl hi] with ω hω
    exact sub_eq_zero.mpr hω.symm

theorem deviation_law (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Measure D) [IsProbabilityMeasure ρ]
    (f : V → D → ℝ) (hf : Measurable (Function.uncurry f))
    (hb : ∀ v z, f v z ∈ Set.Icc (0 : ℝ) 1)
    {T : ℕ} (Z : ℕ → Ω → D) (hz : ∀ t < T, Measurable (Z t))
    (hi : iIndepFun (fun i : Fin T => Z i.val) P)
    (hl : ∀ t < T, P.map (Z t) = ρ) (X : ℕ → Ω → V)
    (hx : ∀ t < T, ∃ a : (Fin t → D) → V, Measurable a ∧ ∀ ω, X t ω = a (observationPast Z t ω)) :
    let M := fun i : Fin (T+1) => deviation ρ f Z X i.val
    ∃ F : Filtration (Fin (T+1)) mΩ,
      (∀ i, F i = MeasurableSpace.comap (observationPast Z i.val) inferInstance) ∧
      M 0 = (fun _ => 0) ∧ Martingale M F P ∧
      ∀ (i : Fin T) (ω : Ω), |M i.succ ω - M i.castSucc ω| ≤ 1 := by
  intro M
  obtain ⟨F, hF, hs⟩ := observation_filtration P Z hz hi
  let A := fun i : Fin T => fun ω => population ρ f (X i.val ω) - f (X i.val ω) (Z i.val ω)
  have hX (i : Fin T) : Measurable[F i.castSucc] (X i.val) := by
    obtain ⟨a, ha, he⟩ := hx i.val i.isLt
    rw [funext he, hF]
    exact ha.comp (Measurable.of_comap_le le_rfl)
  have hA (i : Fin T) : Integrable (A i) P ∧ (∀ ω, |A i ω| ≤ 1) ∧
      P[A i | F i.castSucc] =ᵐ[P] fun _ => 0 :=
    unit_loss_difference P ρ _ (F.le _) f hf hb _ _ (hX i) (hz _ i.isLt) (hl _ i.isLt) (hs i).2
  have obs (i : Fin T) : StronglyMeasurable[F i.succ] (A i) := by
    have step := F.mono (Fin.castSucc_le_succ i)
    have hU : Measurable[F i.succ] (X i.val) := (hX i).mono step le_rfl
    have hpop : StronglyMeasurable (population ρ f) := hf.stronglyMeasurable.integral_prod_right
    exact (hpop.comp_measurable hU).sub (hf.comp (hU.prodMk (hs i).1)).stronglyMeasurable
  have start : M 0 = fun _ => 0 := by
    funext ω
    simp [M, deviation]
  have step (i : Fin T) : M i.succ = M i.castSucc + A i := by
    funext ω
    simp only [M, deviation, A, Fin.val_succ, Fin.val_castSucc, Pi.add_apply, sum_range_succ]
  have good (i : Fin (T+1)) : StronglyMeasurable[F i] (M i) ∧ Integrable (M i) P := by
    induction i using Fin.induction with
    | zero =>
      rw [start]
      exact ⟨stronglyMeasurable_const, integrable_const _⟩
    | succ i ih =>
      rw [step]
      exact ⟨(ih.1.mono (F.mono (Fin.castSucc_le_succ i))).add (obs i), ih.2.add (hA i).1⟩
  have one (i : Fin T) : P[M i.succ | F i.castSucc] =ᵐ[P] M i.castSucc := by
    rw [step]
    refine (condExp_add (good _).2 (hA i).1 _).trans ?_
    rw [condExp_of_stronglyMeasurable (F.le _) (good _).1 (good _).2]
    filter_upwards [(hA i).2.2] with ω he
    exact (congrArg (M i.castSucc ω + ·) he).trans (add_zero _)
  refine ⟨F, hF, start, ⟨fun i => (good i).1, ?_⟩, ?_⟩
  · intro i j
    induction j using Fin.induction with
    | zero =>
      intro hij
      have h : i = 0 := le_antisymm hij (Fin.zero_le _)
      subst i
      rw [condExp_of_stronglyMeasurable (F.le _) (good _).1 (good _).2]
    | succ j ih =>
      intro hij
      rcases eq_or_lt_of_le hij with eq|lt
      · subst i
        rw [condExp_of_stronglyMeasurable (F.le _) (good _).1 (good _).2]
      · have le : i ≤ j.castSucc := Nat.le_of_lt_succ (show i.val < j.val + 1 from lt)
        exact (condExp_condExp_of_le (F.mono le) (F.le _)).symm.trans
          ((condExp_congr_ae (one j)).trans (ih le))
  · intro i ω
    rw [step, Pi.add_apply, add_sub_cancel_left]
    exact (hA i).2.1 ω

end BanditRL.OnlineRisk

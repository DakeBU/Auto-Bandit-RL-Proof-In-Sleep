import BanditRLProof.RL.ScoreEnergy
import BanditRLProof.RL.ConditionalProxy
import BanditRLProof.RL.PredictableSelfNormalized
import BanditRLProof.RL.InternalCover
import BanditRLProof.OFULConcreteHistoryRidgeSelection
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
Agarwal et al., June 27, 2026. Lemma A.16, pp. 194–195, repaired by requiring (A.2) on one common event.
The feature is known at time t and the noise at t+1. The internal net is finite and nonempty.
-/

open MeasureTheory ProbabilityTheory Set Metric Matrix BanditRLProof.OFUL
open scoped NNReal ENNReal

noncomputable section

namespace BanditRLProof.RL.UniformNoise

theorem one_path {Ω : Type*} [m : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ} (hd : 0 < d) (F : Filtration ℕ m)
    (V : Matrix (Fin d) (Fin d) ℝ) (hV : V.PosDef)
    (x : ℕ → Ω → Fin d → ℝ) (e : ℕ → Ω → ℝ)
    (H p : ℝ) (hH : 0 < H) (hp : 0 < p) (hp' : p < 1)
    (hx : ∀ t j, StronglyMeasurable[F t] (fun w => x t w j))
    (he : ∀ t, StronglyMeasurable[F (t+1)] (e t) ∧
      (μ[e t | F t] =ᵐ[μ] 0) ∧ ∀ᵐ w ∂μ, |e t w| ≤ H) :
    ∃ E : Set Ω, MeasurableSet E ∧ μ Eᶜ ≤ ENNReal.ofReal p ∧
      ∀ w ∈ E, ∀ n : ℕ,
        let M := V + finiteHorizonFeatureGram x n w
        let y := finiteHorizonNoiseScore x e n w
        matrixNorm M⁻¹ y ≤ H * Real.sqrt (2 * Real.log
          (Real.sqrt M.det / Real.sqrt V.det / p)) := by
  let E := {w | ∀ n : ℕ,
    let M := V + finiteHorizonFeatureGram x n w
    let y := finiteHorizonNoiseScore x e n w
    matrixNorm M⁻¹ y ≤ H * Real.sqrt (2 * Real.log
      (Real.sqrt M.det / Real.sqrt V.det / p))}
  have ha : StronglyAdapted F (fun t w => match t with
      | 0 => (0:ℝ)
      | i+1 => e i w) := by
    intro t
    cases t with
    | zero => exact stronglyMeasurable_const
    | succ i => exact (he i).1
  have hm : MeasurableSet E := by
    simp only [E,Set.setOf_forall]
    apply MeasurableSet.iInter
    intro n
    let M := fun w => V + finiteHorizonFeatureGram x n w
    let y := fun w => (finiteHorizonNoiseScore x e n w).ofLp
    have hx' (t j) := ((hx t j).mono (F.le t)).measurable
    have hM (j k) : Measurable (fun w => M w j k) :=
      measurable_const.add (measurable_finiteHorizonFeatureGram_apply x hx' n j k)
    have hy (j) : Measurable (fun w => y w j) := by
      simp only [y,finiteHorizonNoiseScore,WithLp.ofLp_toLp]
      exact Finset.measurable_sum _ fun t _ =>
        (hx' t j).mul (((he t).1.mono (F.le _)).measurable)
    have hd' := measurable_matrix_det_of_apply M hM
    apply measurableSet_le (measurable_confidenceWidth_of_apply M y hM hy)
    exact measurable_const.mul ((measurable_const.mul
      (((hd'.sqrt.div_const _).div_const _).log)).sqrt)
  have hr := SelfNormalized.uniform μ V F x e H p hd hV hH hp hp' hx ha
    (fun i => conditional_proxy μ F i (e i) H hH (he i).1 (he i).2.1 (he i).2.2)
  have hg : ENNReal.ofReal (1-p) ≤ μ E :=
    hr.trans (measure_mono fun w hw n => (hw n).2)
  refine ⟨E,hm,?_,fun _ hw => hw⟩
  rw [measure_compl hm (measure_ne_top _ _),measure_univ]
  rw [ENNReal.ofReal_sub _ hp.le,ENNReal.ofReal_one] at hg
  exact tsub_le_iff_right.mpr ((tsub_le_iff_right.mp hg).trans_eq (add_comm _ _))

theorem finite_intersection {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ℝ) (hp : 0 < p) (E : ι → Set Ω)
    (hm : ∀ i, MeasurableSet (E i))
    (hb : ∀ i, μ (E i)ᶜ ≤ ENNReal.ofReal (p / Fintype.card ι))
    (P : Ω → Prop) (hP : ∀ᵐ w ∂μ, P w) :
    ∃ A : Set Ω, MeasurableSet A ∧ ENNReal.ofReal (1-p) ≤ μ A ∧
      ∀ w ∈ A, P w ∧ ∀ i, w ∈ E i := by
  let B := ⋃ i, (E i)ᶜ
  let C := toMeasurable μ {w | ¬ P w}
  have hC : μ C = 0 := (measure_toMeasurable _).trans (ae_iff.mp hP)
  have hB : μ B ≤ ENNReal.ofReal p := by
    calc
      _ ≤ ∑' i, μ (E i)ᶜ := measure_iUnion_le _
      _ = ∑ i, μ (E i)ᶜ := tsum_fintype _
      _ ≤ ∑ _ : ι, ENNReal.ofReal (p / Fintype.card ι) := Finset.sum_le_sum fun i _ => hb i
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
          ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
          mul_div_cancel₀ _ (by positivity)]
  have hBC : μ (B ∪ C) ≤ ENNReal.ofReal p :=
    (measure_union_le _ _).trans (by rwa [hC,add_zero])
  have hm' : MeasurableSet (B ∪ C) :=
    (MeasurableSet.iUnion fun i => (hm i).compl).union (measurableSet_toMeasurable _ _)
  refine ⟨(B ∪ C)ᶜ,hm'.compl,?_,?_⟩
  · rw [measure_compl hm' (measure_ne_top _ _),measure_univ,
      ENNReal.ofReal_sub _ hp.le,ENNReal.ofReal_one]
    exact tsub_le_tsub_left hBC 1
  · intro w hw
    constructor
    · by_contra he
      exact hw (Or.inr (subset_toMeasurable μ {w | ¬ P w} he))
    · intro i
      by_contra he
      exact hw (Or.inl (Set.mem_iUnion.mpr ⟨i,he⟩))

theorem path_extension {Ω : Type*} {d : ℕ}
    (V : Matrix (Fin d) (Fin d) ℝ) (hV : V.PosDef)
    (x : ℕ → Ω → Fin d → ℝ) (e g : ℕ → Ω → ℝ) (w : Ω) (n : ℕ)
    (b r : ℝ) (hr : 0 ≤ r) (he : ∀ i, |e i w - g i w| ≤ 2*r)
    (hg : matrixNorm (V + finiteHorizonFeatureGram x n w)⁻¹
      (finiteHorizonNoiseScore x g n w) ≤ b) :
    matrixNorm (V + finiteHorizonFeatureGram x n w)⁻¹
      (finiteHorizonNoiseScore x e n w) ≤ b + 2 * r * Real.sqrt n := by
  let u := fun i z => e i z - g i z
  have h := (score_energy V hV x u n w).2 r hr (fun i _ => he i)
  have hs : (finiteHorizonNoiseScore x e n w).ofLp =
      (finiteHorizonNoiseScore x g n w).ofLp + (finiteHorizonNoiseScore x u n w).ofLp := by
    ext j
    simp [finiteHorizonNoiseScore,u,mul_sub,Finset.sum_sub_distrib]
  rw [hs]
  exact (matrixNorm_add_le _ (hV.add_posSemidef
    (finiteHorizonFeatureGram_posSemidef x n w)).inv _ _).trans (add_le_add hg h)

theorem simultaneous :
  ∀ {Ω S : Type*} [m : MeasurableSpace Ω] [StandardBorelSpace Ω] [TopologicalSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ} (F : Filtration ℕ m)
    (x : ℕ → Ω → Fin d → ℝ) (C : Set (BoundedContinuousFunction S ℝ))
    (N : Finset (BoundedContinuousFunction S ℝ)) (e : BoundedContinuousFunction S ℝ → ℕ → Ω → ℝ)
    (l H p : ℝ) (r : ℝ≥0),
    0 < d → 0 < l → 0 < H → 0 < p → p < 1 → 0 < r → r ≤ 1 →
    N.Nonempty → (N : Set _) ⊆ C → IsCover r C (N : Set _) →
    (∀ t j, StronglyMeasurable[F t] (fun w => x t w j)) →
    (∀ f ∈ C, ∀ t, StronglyMeasurable[F (t+1)] (e f t) ∧
      (μ[e f t | F t] =ᵐ[μ] 0) ∧ ∀ᵐ w ∂μ, |e f t w| ≤ H) →
    (∀ᵐ w ∂μ, ∀ f ∈ C, ∀ g ∈ C, ∀ t, |e f t w - e g t w| ≤ 2 * dist f g) →
    ∃ E : Set Ω, MeasurableSet E ∧ ENNReal.ofReal (1-p) ≤ μ E ∧
    ∀ w ∈ E, ∀ n : ℕ, ∀ f ∈ C,
      let V := Matrix.scalar (Fin d) l
      let M := V + finiteHorizonFeatureGram x n w
      let y := finiteHorizonNoiseScore x (e f) n w
      matrixNorm M⁻¹ y ≤ H * Real.sqrt (2 * Real.log
        (Real.sqrt M.det / Real.sqrt V.det * N.card / p)) + 2 * (r : ℝ) * Real.sqrt n := by
  intro Ω S m std top μ prob d F x C N e l H p r hd hl hH hp hp' _ _ hn hsub hcov hx he hc
  let V := Matrix.scalar (Fin d) l
  have hv : V.PosDef := scalarIdentity_posDef l hl
  have hcard : (0:ℝ) < N.card := by exact_mod_cast Finset.card_pos.mpr hn
  have hcard' : (1:ℝ) ≤ N.card := by exact_mod_cast Finset.card_pos.mpr hn
  let q := p / (N.card : ℝ)
  have hq : 0 < q := div_pos hp hcard
  have hq' : q < 1 := (div_lt_iff₀ hcard).mpr (by rw [one_mul]; exact hp'.trans_le hcard')
  choose E hm hb hu using fun i : ↥N =>
    one_path μ hd F V hv x (e i.val) H q hH hq hq' hx (he i.val (hsub i.property))
  haveI : Nonempty ↥N := by
    obtain ⟨f,hf⟩ := hn
    exact ⟨f,hf⟩
  have hb' (i : ↥N) : μ (E i)ᶜ ≤ ENNReal.ofReal (p / Fintype.card ↥N) := by
    rw [Fintype.card_coe]
    exact hb i
  obtain ⟨A,hA,hpA,ha⟩ := finite_intersection μ p hp E hm hb' _ hc
  refine ⟨A,hA,hpA,?_⟩
  intro w hw n f hf
  obtain ⟨g,hg,hfg⟩ := ((Covering.internal_cover _ _).1 _).mp hcov f hf
  let j : ↥N := ⟨g,hg⟩
  have hu' := hu j w ((ha w hw).2 j) n
  have hdif (i) : |e f i w - e g i w| ≤ 2 * (r : ℝ) :=
    ((ha w hw).1 f hf g (hsub hg) i).trans (mul_le_mul_of_nonneg_left hfg (by norm_num))
  have hrewrite (a : ℝ) : a / q = a * N.card / p := by
    unfold q
    field_simp
  dsimp only at hu' ⊢
  rw [hrewrite] at hu'
  exact path_extension V hv x (e f) (e g) w n _ r r.coe_nonneg hdif hu'

end BanditRLProof.RL.UniformNoise

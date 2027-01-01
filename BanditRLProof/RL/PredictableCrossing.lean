import BanditRLProof.OFULSelfNormalizedMarkov

/-!
Agarwal et al., June 27, 2026, Appendix A, p. 191. Derived all-time crossing inequality for the predictable repair of Lemma A.9.
Localize both time and the observed coordinates. The stopped process uses the existing finite-horizon
Gaussian-mixture bound without an a priori uniform bound on the original features.
-/

open MeasureTheory ProbabilityTheory Matrix BanditRLProof.OFUL
open scoped NNReal ENNReal

noncomputable section

namespace BanditRLProof.RL.SelfNormalized

theorem padded_sum (n N : ℕ) (hn : n ≤ N) (a b : ℕ → ℝ)
    (ha : ∀ i < n, b i = a i) (hb : ∀ i, n ≤ i → i < N → b i = 0) :
    (∑ i ∈ Finset.range N, b i) = ∑ i ∈ Finset.range n, a i := by
  have hs := Finset.range_mono hn
  rw [← Finset.sum_subset hs (f := b) (by
    intro i hi h
    exact hb i (not_lt.mp (mt Finset.mem_range.mpr h)) (Finset.mem_range.mp hi))]
  exact Finset.sum_congr rfl (fun i hi => ha i (Finset.mem_range.mp hi))

theorem freeze {Ω : Type*} {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (x y : ℕ → Ω → Fin d → ℝ) (e f : ℕ → Ω → ℝ) (c : ℕ → ℝ≥0)
    (n N : ℕ) (w : Ω) (hn : n ≤ N)
    (hx : ∀ i < n, y i w = x i w) (he : ∀ i < n, f i w = e i w)
    (hz : ∀ i, n ≤ i → i < N → y i w = 0) :
    finiteHorizonDetRatioInvGramExponential V y f c N w =
      finiteHorizonDetRatioInvGramExponential V x e c n w := by
  have hs : finiteHorizonNoiseScore y f N w = finiteHorizonNoiseScore x e n w := by
    ext j
    simp only [finiteHorizonNoiseScore, WithLp.ofLp_toLp]
    refine padded_sum n N hn _ _ ?_ ?_
    · intro i hi; rw [hx i hi,he i hi]
    · intro i hi hN; simp [hz i hi hN]
  have hg : finiteHorizonVarianceGram y c N w = finiteHorizonVarianceGram x c n w := by
    ext j k
    unfold finiteHorizonVarianceGram prefixFeatureGram varianceWeightedFeature
    refine padded_sum n N hn _ _ ?_ ?_
    · intro i hi; simp only [hx i hi]
    · intro i hi hN; simp [hz i hi hN]
  unfold finiteHorizonDetRatioInvGramExponential
  rw [hg,hs]

theorem prefix_measurable {Ω : Type*} [m : MeasurableSpace Ω] {d : ℕ}
    (V : Matrix (Fin d) (Fin d) ℝ) (hp : V.PosDef) (F : Filtration ℕ m)
    (x : ℕ → Ω → Fin d → ℝ) (e : ℕ → Ω → ℝ) (c : ℕ → ℝ≥0)
    (hx : ∀ i j, StronglyMeasurable[F i] (fun w => x i w j))
    (he : StronglyAdapted F (fun t w => match t with
      | 0 => 0
      | i+1 => e i w)) (n : ℕ) :
    Measurable[F n] (finiteHorizonDetRatioInvGramExponential V x e c n) := by
  let y := fun i => if i < n then x i else 0
  let f := fun i => if i < n then e i else 0
  have hy : ∀ i j, Measurable[F n] (fun w => y i w j) := by
    intro i j
    by_cases h : i < n
    · simp only [y, if_pos h]
      exact ((hx i j).mono (F.mono h.le)).measurable
    · simp only [y, if_neg h, Pi.zero_apply]
      exact measurable_const
  have hf : ∀ i, Measurable[F n] (f i) := by
    intro i
    by_cases h : i < n
    · simp only [f, if_pos h]
      have ht : StronglyMeasurable[F (i+1)] (e i) := he (i+1)
      exact (ht.mono (F.mono h)).measurable
    · simp only [f, if_neg h]
      exact measurable_const
  have eq : finiteHorizonDetRatioInvGramExponential V y f c n =
      finiteHorizonDetRatioInvGramExponential V x e c n := by
    funext w
    refine freeze V x y e f c n n w le_rfl ?_ ?_ ?_
    · intro i hi; simp [y,hi]
    · intro i hi; simp [f,hi]
    · intro i h h'; exact False.elim (h'.not_ge h)
  rw [← eq]
  letI : MeasurableSpace Ω := F n
  exact measurable_finiteHorizonDetRatioInvGramExponential V hp y f c n hy hf

theorem crossing :
  ∀ {Ω : Type*} [m : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (F : Filtration ℕ m) (x : ℕ → Ω → Fin d → ℝ) (e : ℕ → Ω → ℝ) (c : ℕ → ℝ≥0)
    (p : ℝ), 0 < d → V.PosDef → 0 < p →
    (∀ i j, StronglyMeasurable[F i] (fun w => x i w j)) →
    StronglyAdapted F (fun t w => match t with
      | 0 => 0
      | i+1 => e i w) →
    (∀ i, HasCondSubgaussianMGF (F i) (F.le i) (e i) (c i) μ) →
    μ {w | ∃ n : ℕ, (ENNReal.ofReal p)⁻¹ ≤
      finiteHorizonDetRatioInvGramExponential V x e c n w} ≤ ENNReal.ofReal p := by
  classical
  intro Ω m inst μ prob d V F x e c p hd hV hp hx he hc
  letI : NeZero d := ⟨hd.ne'⟩
  let M := finiteHorizonDetRatioInvGramExponential V x e c
  let B := (ENNReal.ofReal p)⁻¹
  let A (N : ℕ) := {w | ∃ n ≤ N, B ≤ M n w ∧
    ∀ i < n, ∀ j, |x i w j| ≤ (N:ℝ)}
  have incr : Monotone A := by
    intro N K h w hw
    obtain ⟨n,hn,hc',hbound⟩ := hw
    exact ⟨n,hn.trans h,hc', fun i hi j => (hbound i hi j).trans (by exact_mod_cast h)⟩
  have cover : {w | ∃ n, B ≤ M n w} ⊆ ⋃ N, A N := by
    rintro w ⟨n,hn⟩
    let g : Fin n × Fin d → ℝ := fun a => |x a.1 w a.2|
    obtain ⟨b,hb⟩ := (Set.finite_range g).bddAbove
    obtain ⟨K,hK⟩ := exists_nat_gt b
    apply Set.mem_iUnion.mpr
    refine ⟨max n K,n,le_max_left _ _,hn,?_⟩
    intro i hi j
    have hj : |x i w j| ≤ b := hb (Set.mem_range_self (f := g) (⟨i,hi⟩,j))
    exact (hj.trans hK.le).trans (Nat.cast_le.mpr (le_max_right n K))
  apply (measure_mono cover).trans
  rw [incr.measure_iUnion]
  refine iSup_le ?_
  intro N
  let keep (i : ℕ) (w : Ω) :=
    (∀ k ≤ i, M k w < B) ∧ ∀ j, |x i w j| ≤ (N:ℝ)
  let y (i : ℕ) (w : Ω) : Fin d → ℝ := if keep i w then x i w else 0
  have hkeep (i : ℕ) : MeasurableSet[F i] {w | keep i w} := by
    simp only [keep,Set.setOf_and,Set.setOf_forall]
    apply MeasurableSet.inter
    · refine MeasurableSet.iInter (fun k => MeasurableSet.iInter (fun hki => ?_))
      have hm : Measurable[F i] (M k) :=
        (prefix_measurable V hV F x e c hx he k).mono (F.mono hki) le_rfl
      exact measurableSet_lt hm measurable_const
    · letI : MeasurableSpace Ω := F i
      exact MeasurableSet.iInter (fun j => measurableSet_le (hx i j).measurable.abs measurable_const)
  have hy (i : ℕ) (j : Fin d) : StronglyMeasurable[F i] (fun w => y i w j) := by
    have h : StronglyMeasurable[F i] (fun w => if keep i w then x i w j else (0 : ℝ)) :=
      StronglyMeasurable.ite (hkeep i) (hx i j) stronglyMeasurable_const
    simpa only [y, apply_ite (fun v : Fin d → ℝ => v j), Pi.zero_apply] using h
  let bound (θ : EuclideanSpace ℝ (Fin d)) (_ : ℕ) :=
    ∑ j, |WithLp.ofLp θ j| * (N:ℝ)
  have hb (θ : EuclideanSpace ℝ (Fin d)) (i : ℕ) (w : Ω) :
      |WithLp.ofLp θ ⬝ᵥ y i w| ≤ bound θ i := by
    unfold dotProduct bound
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    by_cases h : keep i w
    · simpa only [y, if_pos h] using h.2 j
    · simp [y,h]
  have htail := measure_invOfReal_le_finiteHorizonDetRatioInvGramExponential_le
    μ V hV F y e c bound hy he (fun θ i => by unfold bound; positivity) hb N
    (fun i _ => hc i) p hp
  refine (measure_mono ?_).trans htail
  rintro w ⟨n,hn,hit,small⟩
  have anyhit : ∃ k, B ≤ M k w := ⟨n,hit⟩
  let k := Nat.find anyhit
  have hk : k ≤ n := Nat.find_min' anyhit hit
  have hh : B ≤ M k w := Nat.find_spec anyhit
  have hf : finiteHorizonDetRatioInvGramExponential V y e c N w = M k w := by
    refine freeze V x y e e c k N w (hk.trans hn) ?_ (fun _ _ => rfl) ?_
    · intro i hi
      have cond : keep i w := ⟨fun j hj =>
        lt_of_not_ge (Nat.find_min anyhit (hj.trans_lt hi)),small i (hi.trans_le hk)⟩
      exact if_pos cond
    · intro i hi _
      have cond : ¬keep i w := fun h => hh.not_gt (h.1 k hi)
      exact if_neg cond
  exact hh.trans_eq hf.symm

end BanditRLProof.RL.SelfNormalized

import Mathlib

/-!
Agarwal et al., June 27, 2026, Lemma 3.1, printed p. 39.

A bounded spanning image need not support an exact design. With a compact
image, maximize the determinant on the convex hull of rank-one moments.
Positive weights lie on a common trace hyperplane, saving one support point.
-/

open Matrix MeasureTheory Module
namespace BanditRLProof.ExperimentDesign

/-- The scalar feature at state n in a one-action self-loop model. -/
noncomputable def sample (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

/-- A positive maximum of the squared feature characterizes exact scalar design. -/
theorem scalar_criterion :
  ∀ {X : Type*} [MeasurableSpace X] (φ : X → ℝ) (_ : Measurable φ),
    (∃ μ : Measure X, IsProbabilityMeasure μ ∧
      0 < (∫ x, φ x ^ 2 ∂μ) ∧ ∀ x, φ x ^ 2 / (∫ y, φ y ^ 2 ∂μ) ≤ 1) ↔
    (∃ z, 0 < φ z ^ 2 ∧ ∀ x, φ x ^ 2 ≤ φ z ^ 2) := by
  intro X _ φ hφ
  constructor
  · rintro ⟨μ, hμ, hp, hb⟩
    have hi : Integrable (fun x => φ x ^ 2) μ := by
      by_contra h
      exact hp.ne' (integral_undef h)
    obtain ⟨z, hz⟩ := exists_integral_le hi
    exact ⟨z, hp.trans_le hz, fun x => (div_le_one hp |>.mp (hb x)).trans hz⟩
  · rintro ⟨z, hp, hb⟩
    refine ⟨Measure.dirac z, inferInstance, ?_⟩
    rw [integral_dirac' _ _ (hφ.pow_const 2).stronglyMeasurable]
    exact ⟨hp, fun x => (div_le_one hp).mpr (hb x)⟩

/-- Bounded positive features with a complete linear backup can defeat every probability law. -/
theorem no_design :
  (∀ n, 0 < sample n ∧ sample n < 1) ∧
  (∀ θ : ℝ, ∃ w : ℝ, ∀ n, 0 + (∫ m, θ * sample m ∂Measure.dirac n) = w * sample n) ∧
  (∀ μ : Measure ℕ, IsProbabilityMeasure μ →
    0 < (∫ m, sample m ^ 2 ∂μ) ∧
    ∃ n, 1 < sample n ^ 2 / (∫ m, sample m ^ 2 ∂μ)) := by
  have hb (n : ℕ) : 0 < sample n ∧ sample n < 1 := by
    unfold sample
    have h : 1 < (n:ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    constructor
    · exact sub_pos.mpr ((div_lt_one (by linarith)).mpr h)
    · exact sub_lt_self _ (by positivity)
  refine ⟨hb, fun θ => ⟨θ, fun n => by rw [integral_dirac, zero_add]⟩, ?_⟩
  intro μ _
  have hi : Integrable (fun n => sample n ^ 2) μ := by
    refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun n => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (hb n).1.le (hb n).2.le
  obtain ⟨i, hmin⟩ := exists_le_integral hi
  have hp := lt_of_lt_of_le (pow_pos (hb i).1 2) hmin
  obtain ⟨j, hj⟩ := exists_integral_le hi
  refine ⟨hp, j+1, (one_lt_div hp).mpr (hj.trans_lt ?_)⟩
  have h : sample j < sample (j+1) := by
    unfold sample
    push_cast
    exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity) (by linarith)) _
  exact pow_lt_pow_left₀ h (hb j).1.le (by decide)

/-- Parameterize mixtures by finitely many compact products of a simplex and the generating set. -/
theorem compact_hull {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hk : IsCompact K) :
    IsCompact (convexHull ℝ K) := by
  classical
  let mix (n : ℕ) (a : (Fin n → ℝ) × (Fin n → E)) := ∑ i, a.1 i • a.2 i
  let C (n : ℕ) := (stdSimplex ℝ (Fin n)) ×ˢ (Set.univ.pi fun _ : Fin n => K)
  have eq : convexHull ℝ K = ⋃ n ∈ Finset.range (finrank ℝ E + 2), mix n '' C n := by
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx
      rw [convexHull_eq_union] at hx
      obtain ⟨t, ht, ha, hx⟩ := Set.mem_iUnion.mp hx |>.imp fun _ h =>
        (Set.mem_iUnion.mp h).imp fun _ h => Set.mem_iUnion.mp h
      obtain ⟨w, hw, hw1, hwx⟩ := Finset.mem_convexHull'.mp hx
      let e := (Fintype.equivFin t).symm
      have hn := ha.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      refine Set.mem_iUnion₂.mpr ⟨Fintype.card t, Finset.mem_range.mpr (Nat.lt_succ_of_le hn),
        (fun i => w (e i), fun i => (e i).val), ⟨⟨fun i => hw _ (e i).property, ?_⟩,
        fun i _ => ht (e i).property⟩, ?_⟩
      · exact (e.sum_comp (fun i : t => w i)).trans ((t.sum_attach w).trans hw1)
      · exact (e.sum_comp (fun i : t => w i • (i : E))).trans
          ((t.sum_attach (fun y => w y • y)).trans hwx)
    · intro x hx
      obtain ⟨n, _, ⟨w,z⟩, ⟨⟨hw,h1⟩,hz⟩, rfl⟩ := Set.mem_iUnion₂.mp hx
      exact mem_convexHull_of_exists_fintype w z hw h1 (fun i => hz i (Set.mem_univ i)) rfl
  rw [eq]
  apply Set.Finite.isCompact_biUnion (Finset.finite_toSet _)
  intro n _
  exact ((isCompact_stdSimplex ℝ (Fin n)).prod (isCompact_univ_pi fun _ => hk)).image
    (show Continuous (mix n) by unfold mix; fun_prop)

section
variable {d : ℕ} {K : Set (Fin d → ℝ)}
/-- A single observation contributes this rank-one second moment. -/
noncomputable def atom (v : Fin d → ℝ) := vecMulVec v v

/-- Every mixture of real rank-one second moments is positive semidefinite. -/
theorem semidefinite {M : Matrix (Fin d) (Fin d) ℝ}
    (h : M ∈ convexHull ℝ (atom '' K)) : M.PosSemidef := by
  apply convexHull_min (t := {N : Matrix (Fin d) (Fin d) ℝ | N.PosSemidef}) _ _ h
  · rintro _ ⟨v, _, rfl⟩
    show (atom v).PosSemidef
    simpa [atom] using posSemidef_vecMulVec_self_star v
  · intro A hA B hB a b ha hb _
    exact (PosSemidef.smul hA ha).add (PosSemidef.smul hB hb)

/-- A uniform mixture on a spanning basis has positive determinant. -/
theorem seed [NeZero d] (hs : Submodule.span ℝ K = ⊤) :
    ∃ M ∈ convexHull ℝ (atom '' K), M.PosDef := by
  classical
  obtain ⟨s,hsub,hcard,hspan,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ K
  rw [hs] at hspan hcard
  have hn : 0 < s.card := by simpa [hcard] using (NeZero.pos d)
  let p := (s.card : ℝ)⁻¹
  have hp : 0 < p := by unfold p; positivity
  have hw : ∑ _v ∈ s, p = 1 := by
    simp [p, nsmul_eq_mul, hn.ne']
  let M := ∑ v ∈ s, p • atom v
  have hM : M ∈ convexHull ℝ (atom '' K) := by
    unfold M
    rw [← Finset.centerMass_eq_of_sum_1 _ _ hw]
    exact s.centerMass_mem_convexHull (fun _ _ => hp.le) (by rw [hw]; norm_num)
      (fun v hv => ⟨v, hsub hv, rfl⟩)
  refine ⟨M, hM, posDef_iff_dotProduct_mulVec.mpr ⟨(semidefinite hM).1, ?_⟩⟩
  intro x hx
  have hex : ∃ v ∈ s, x ⬝ᵥ v ≠ 0 := by
    by_contra! h
    apply hx
    apply dotProduct_self_eq_zero.mp
    have hmem : x ∈ Submodule.span ℝ (s : Set (Fin d → ℝ)) := by rw [hspan]; trivial
    exact Submodule.span_induction (p := fun y _ => x ⬝ᵥ y = 0) h (dotProduct_zero x)
      (fun u v _ _ hu hv => by dsimp only at hu hv ⊢; rw [dotProduct_add, hu, hv, add_zero])
      (fun c u _ hu => by dsimp only at hu ⊢; rw [dotProduct_smul, hu, smul_zero]) hmem
  have he (v : Fin d → ℝ) : x ⬝ᵥ ((p • atom v) *ᵥ x) = p * (x ⬝ᵥ v)^2 := by
    have eq : atom v *ᵥ x = (v ⬝ᵥ x) • v := by
      ext i
      simp [atom, vecMulVec_mulVec, mul_comm]
    rw [smul_mulVec, eq, dotProduct_smul, dotProduct_smul, dotProduct_comm v x,
      smul_eq_mul, smul_eq_mul, sq]
  simp only [M, star_trivial, sum_mulVec, dotProduct_sum, he]
  obtain ⟨v, hv, hvx⟩ := hex
  exact Finset.sum_pos' (fun y _ => mul_nonneg hp.le (sq_nonneg _))
    ⟨v, hv, mul_pos hp (sq_pos_of_ne_zero hvx)⟩
end

section
variable {d : ℕ}

/-- A rank-one perturbation reads the leverage from the determinant. -/
theorem det_step (M : Matrix (Fin d) (Fin d) ℝ) (h : M.PosDef) (v : Fin d → ℝ) (t : ℝ) :
    (M + t • vecMulVec v v).det = M.det * (1 + t * (v ⬝ᵥ (M⁻¹ *ᵥ v))) := by
  have h1 : t • vecMulVec v v = replicateCol Unit (t • v) * replicateRow Unit v := by
    ext i j
    simp [mul_apply, vecMulVec, mul_assoc]
  have h2 : M⁻¹ * replicateCol Unit (t • v) = replicateCol Unit (M⁻¹ *ᵥ (t • v)) := by
    ext i j
    simp [mul_apply, mulVec, dotProduct]
  rw [h1, det_add_replicateCol_mul_replicateRow (isUnit_iff_ne_zero.mpr h.det_pos.ne'),
    Matrix.mul_assoc, h2, det_unique (n := Unit), Matrix.add_apply, Matrix.one_apply_eq,
    replicateRow_mul_replicateCol_apply, mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- Compare right derivatives at zero after clearing the normalization denominator. -/
theorem slope_cap (a : ℝ) (h : ∀ t : ℝ, 0 < t → 1+t*a ≤ (1+t)^d) : a ≤ d := by
  have hd : HasDerivAt (fun t : ℝ => (1+t)^d) (d : ℝ) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_add 1).pow d)
  apply ge_of_tendsto hd.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  simp only [zero_add, add_zero, one_pow, smul_eq_mul]
  rw [le_inv_mul_iff₀ hp]
  linarith [h t hp]

/-- Each trial adds one rank-one moment, normalized to keep total mass one. -/
theorem leverage_cap {K : Set (Matrix (Fin d) (Fin d) ℝ)} (hc : Convex ℝ K)
    (M : Matrix (Fin d) (Fin d) ℝ) (hp : M.PosDef) (hm : IsMaxOn Matrix.det K M)
    (hM : M ∈ K) (v : Fin d → ℝ) (hv : vecMulVec v v ∈ K) :
    v ⬝ᵥ (M⁻¹ *ᵥ v) ≤ (d : ℝ) := by
  apply slope_cap
  intro t ht
  have ht1 : 0 < 1+t := by linarith
  have hin : (1+t)⁻¹ • (M + t • vecMulVec v v) ∈ K := by
    rw [smul_add, smul_smul]
    refine hc hM hv (inv_pos.mpr ht1).le (by positivity) ?_
    field_simp
  have hdet : ((1+t)⁻¹ • (M + t • vecMulVec v v)).det ≤ M.det := hm hin
  rw [det_smul, Fintype.card_fin, det_step M hp, inv_pow, inv_mul_le_iff₀ (by positivity)] at hdet
  rw [mul_comm _ M.det] at hdet
  exact le_of_mul_le_mul_left hdet hp.det_pos
end

/-- Trace fixes the sum of coefficients. Only the unordered pairs of coordinates are needed. -/
theorem face_size {d : ℕ} [NeZero d] (N : Matrix (Fin d) (Fin d) ℝ)
    (s : Finset (Matrix (Fin d) (Fin d) ℝ))
    (ha : AffineIndependent ℝ (fun A : s => A.val))
    (hs : ∀ A ∈ s, ∀ i j, A i j = A j i)
    (ht : ∀ A ∈ s, trace (N * A) = d) :
    s.card ≤ d*(d+1)/2 := by
  classical
  let pack (A : s) : Sym2 (Fin d) → ℝ := Sym2.lift ⟨fun i j => A.val i j, hs A.val A.property⟩
  have hi : LinearIndependent ℝ pack := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw
    have h0 : ∑ A : s, w A • A.val = 0 := by
      ext i j
      have hh := congrFun hw s(i, j)
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hh
      rw [Matrix.sum_apply, Matrix.zero_apply]
      exact hh
    have h1 := congrArg (fun B => trace (N * B)) h0
    have htr (A : s) : trace (N * A.val) = d := ht A.val A.property
    simp only [Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, htr,
      smul_eq_mul, ← Finset.sum_mul, mul_zero, trace_zero] at h1
    have hw0 := (mul_eq_zero.mp h1).resolve_right (by exact_mod_cast (NeZero.ne d))
    exact fun A => affineIndependent_iff.mp ha Finset.univ w hw0 h0 A (Finset.mem_univ A)
  have hn := hi.fintype_card_le_finrank
  simpa [finrank_pi, Sym2.card, Nat.choose_two_right, Nat.mul_comm] using hn

/-- Discard zero weights. The mean leverage equals the upper bound, so all retained points attain it. -/
theorem tight_weights {d : ℕ} {K : Set (Matrix (Fin d) (Fin d) ℝ)}
    {M : Matrix (Fin d) (Fin d) ℝ} (hp : M.PosDef)
    (hm : M ∈ convexHull ℝ K) (hb : ∀ A ∈ K, trace (M⁻¹ * A) ≤ d) :
    ∃ (s : Finset (Matrix (Fin d) (Fin d) ℝ)) (p : Matrix (Fin d) (Fin d) ℝ → ℝ),
      ↑s ⊆ K ∧ AffineIndependent ℝ (fun A : s => A.val) ∧
      (∀ A ∈ s, 0 < p A) ∧ (∑ A ∈ s, p A) = 1 ∧ (∑ A ∈ s, p A • A) = M ∧
      (∀ A ∈ s, trace (M⁻¹ * A) = d) := by
  classical
  rw [convexHull_eq_union] at hm
  obtain ⟨t, ht, ha, hx⟩ := Set.mem_iUnion.mp hm |>.imp fun _ h =>
    (Set.mem_iUnion.mp h).imp fun _ h => Set.mem_iUnion.mp h
  obtain ⟨w,hw,h1,hM⟩ := Finset.mem_convexHull'.mp hx
  let s := t.filter (fun A => 0 < w A)
  have hst : (↑s : Set (Matrix (Fin d) (Fin d) ℝ)) ⊆ ↑t := by
    intro A hA
    change A ∈ s at hA
    exact (Finset.mem_filter.mp hA).1
  have hz (A) (hA : A ∈ t) (h : A ∉ s) : w A = 0 :=
    le_antisymm (le_of_not_gt fun hp => h (Finset.mem_filter.mpr ⟨hA,hp⟩)) (hw A hA)
  have hsum : ∑ A ∈ s, w A = 1 :=
    (Finset.sum_subset (Finset.filter_subset _ _) hz).trans h1
  have he : ∑ A ∈ s, w A • A = M :=
    (Finset.sum_subset (Finset.filter_subset _ _)
      (fun A hA h => by rw [hz A hA h, zero_smul])).trans hM
  have pos (A) (h : A ∈ s) : 0 < w A := (Finset.mem_filter.mp h).2
  refine ⟨s,w,hst.trans ht,ha.mono hst,pos,hsum,he,?_⟩
  have eq : ∑ A ∈ s, w A * trace (M⁻¹ * A) = ∑ A ∈ s, w A * (d:ℝ) := by
    have H := congrArg (fun B => trace (M⁻¹ * B)) he
    simp only [Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul,
      nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hp.det_pos.ne'), trace_one, Fintype.card_fin] at H
    rw [H, ← Finset.sum_mul, hsum, one_mul]
  intro A hA
  apply mul_left_cancel₀ (pos A hA).ne'
  exact (Finset.sum_eq_sum_iff_of_le (fun B hB =>
    mul_le_mul_of_nonneg_left (hb B (ht (hst hB))) (pos B hB).le)).mp eq A hA

set_option maxHeartbeats 600000 in
/-- A compact spanning image has a positive definite determinant maximizer with bounded leverage. -/
theorem optimal_moment {d : ℕ} [NeZero d] {K : Set (Fin d → ℝ)}
    (hk : IsCompact K) (hs : Submodule.span ℝ K = ⊤) :
    ∃ M ∈ convexHull ℝ (atom '' K), M.PosDef ∧
      IsMaxOn Matrix.det (convexHull ℝ (atom '' K)) M ∧
      ∀ v ∈ K, v ⬝ᵥ (M⁻¹ *ᵥ v) ≤ (d : ℝ) := by
  obtain ⟨A, ha, hpa⟩ := seed hs
  have hc : Continuous (atom (d := d)) :=
    continuous_matrix fun i j => (continuous_apply i).mul (continuous_apply j)
  obtain ⟨M, hm, hmax⟩ := (compact_hull (hk.image hc)).exists_isMaxOn ⟨A,ha⟩
    (f := Matrix.det) continuous_id.matrix_det.continuousOn
  have hp : M.PosDef := (semidefinite hm).posDef_iff_isUnit.mpr
    ((isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr
      (hpa.det_pos.trans_le (show A.det ≤ M.det from hmax ha)).ne'))
  exact ⟨M, hm, hp, hmax, fun v hv =>
    leverage_cap (convex_convexHull ℝ _) M hp hmax hm v
      (subset_convexHull ℝ _ ⟨v,hv,rfl⟩)⟩

/-- Repair of Lemma 3.1 for compact feature images in positive dimension. Weights are read on s only. -/
theorem compact_design :
  ∀ {X : Type*} {d : ℕ} [NeZero d] (φ : X → Fin d → ℝ),
    IsCompact (Set.range φ) →
    Submodule.span ℝ (Set.range φ) = ⊤ →
    ∃ (s : Finset X) (p : X → ℝ),
      s.card ≤ d*(d+1)/2 ∧ (∀ x ∈ s, 0 < p x) ∧ (∑ x ∈ s, p x) = 1 ∧
      let M := ∑ x ∈ s, p x • Matrix.vecMulVec (φ x) (φ x)
      M.PosDef ∧ ∀ x, φ x ⬝ᵥ (M⁻¹ *ᵥ φ x) ≤ (d : ℝ) := by
  classical
  intro X d _ φ hk hs
  obtain ⟨M,hm,hp,_,hb⟩ := optimal_moment hk hs
  have ht : ∀ A ∈ atom '' Set.range φ, trace (M⁻¹ * A) ≤ (d:ℝ) := by
    rintro _ ⟨v, hv, rfl⟩
    rw [atom, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
    exact hb v hv
  obtain ⟨s,w,hsub,ha,hw,hw1,hM,he⟩ := tight_weights hp hm ht
  have hsym : ∀ A ∈ s, ∀ i j, A i j = A j i := by
    intro A hA
    obtain ⟨v,_,rfl⟩ := hsub hA
    exact fun i j => mul_comm _ _
  have hn := face_size M⁻¹ s ha hsym he
  let f := atom ∘ φ
  have hex : ∀ A ∈ s, ∃ x, f x = A := by
    intro A hA
    obtain ⟨_,⟨x,rfl⟩,rfl⟩ := hsub hA
    exact ⟨x,rfl⟩
  haveI : Nonempty X := by
    obtain ⟨A,hA⟩ := Finset.nonempty_of_ne_empty (s := s) (by
      intro h
      simp [h] at hw1)
    exact (hex A hA).nonempty
  choose! g hg using hex
  have hinj : Set.InjOn g s := fun A hA B hB h =>
    (hg A hA).symm.trans ((congrArg f h).trans (hg B hB))
  refine ⟨s.image g, w ∘ f, Finset.card_image_le.trans hn, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hx
    simpa only [Function.comp_apply, hg A hA] using hw A hA
  · rw [Finset.sum_image hinj]
    exact (Finset.sum_congr rfl fun A hA => congrArg w (hg A hA)).trans hw1
  · have hcov : (∑ x ∈ s.image g, w (f x) • f x) = M := by
      rw [Finset.sum_image hinj]
      exact (Finset.sum_congr rfl fun A hA =>
        congrArg (fun B => w B • B) (hg A hA)).trans hM
    change (∑ x ∈ s.image g, w (f x) • f x).PosDef ∧
      ∀ x, φ x ⬝ᵥ ((∑ y ∈ s.image g, w (f y) • f y)⁻¹ *ᵥ φ x) ≤ (d : ℝ)
    rw [hcov]
    exact ⟨hp, fun x => hb _ ⟨x,rfl⟩⟩

end BanditRLProof.ExperimentDesign

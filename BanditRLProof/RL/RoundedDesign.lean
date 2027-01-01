import BanditRLProof.RL.FixedRegression
import BanditRLProof.RL.OptimalDesign
/-!
Agarwal et al., June 27, 2026, Theorem 3.2, printed pp. 39 to 42.
Rounded observations use the actual count in the least squares estimator.
The nominal budget controls the final uniform squared prediction error.
The statistical claim concerns one fixed regression with independent noises.
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal
namespace BanditRLProof.FixedRegression
variable {X : Type*} {d : ℕ}

/-- Total number of observations after rounding each support weight upwards. -/
noncomputable def quota (s : Finset X) (p : X → ℝ) (N : ℕ) : ℕ :=
  ∑ x ∈ s, ⌈(N : ℝ) * p x⌉₊

/-- Rows with the required multiplicities, characterized by sums against arbitrary test functions. -/
def allocations (s : Finset X) (p : X → ℝ) (N : ℕ) (a : Fin (quota s p N) → X) : Prop :=
  ∀ f : X → ℝ, ∑ i, f (a i) = ∑ x ∈ s, (⌈(N : ℝ) * p x⌉₊ : ℝ) * f x

/-- A finite design with the support, invertibility and leverage guarantees of Lemma 3.1. -/
def validPlan (φ : X → Fin d → ℝ) (s : Finset X) (p : X → ℝ) : Prop :=
  s.card ≤ d*(d+1)/2 ∧ (∀ x ∈ s, 0 < p x) ∧ (∑ x ∈ s, p x) = 1 ∧
  let M := ∑ x ∈ s, p x • vecMulVec (φ x) (φ x)
  M.PosDef ∧ ∀ x, φ x ⬝ᵥ (M⁻¹ *ᵥ φ x) ≤ (d:ℝ)

/-- Enumerate the disjoint union of the copies assigned to each support point. -/
theorem enumerate_rows (s : Finset X) (p : X → ℝ) (N : ℕ) :
    ∃ a, allocations s p N a := by
  classical
  let T := Σ x : s, Fin ⌈(N:ℝ) * p x⌉₊
  have he : Fintype.card T = quota s p N := by
    unfold T quota
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact s.sum_attach (fun x => ⌈(N:ℝ) * p x⌉₊)
  let e := (Fintype.equivFinOfCardEq he).symm
  refine ⟨fun i => (e i).1.val, ?_⟩
  intro f
  refine (e.sum_comp (fun x : T => f x.1.val)).trans ?_
  unfold T
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact s.sum_attach (fun x => (⌈(N:ℝ) * p x⌉₊ : ℝ) * f x)

/-- Each rounded weight costs at most one additional observation. -/
theorem quota_bounds (s : Finset X) (p : X → ℝ) (N : ℕ)
    (hp : ∀ x ∈ s, 0 < p x) (hs : ∑ x ∈ s, p x = 1) :
    N ≤ quota s p N ∧ quota s p N ≤ N+s.card := by
  have h1 : ∑ x ∈ s, (N:ℝ) * p x = N := by rw [← Finset.mul_sum, hs, mul_one]
  have lo : (N:ℝ) ≤ quota s p N := by
    unfold quota
    rw [Nat.cast_sum]
    exact h1.ge.trans (Finset.sum_le_sum fun x _ => Nat.le_ceil _)
  have hi : (quota s p N : ℝ) ≤ (N:ℝ)+s.card := by
    unfold quota
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ x ∈ s, ((N:ℝ)*p x + 1) := Finset.sum_le_sum fun x hx =>
        (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (hp x hx).le)).le
      _ = _ := by rw [Finset.sum_add_distrib, h1]; simp
  exact ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩

/-- Complete the square against an inverse-moment feature vector. -/
theorem evaluation_cap (A : Matrix (Fin d) (Fin d) ℝ) (ha : A.PosDef)
    (v u : Fin d → ℝ) (C : ℝ) (hc : 0 < C) (hv : v ⬝ᵥ (A⁻¹ *ᵥ v) ≤ C) :
    (u ⬝ᵥ v)^2 ≤ C * (u ⬝ᵥ (A *ᵥ u)) := by
  let w := A⁻¹ *ᵥ v
  have hw : A *ᵥ w = v := by
    unfold w
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha.det_pos.ne'), one_mulVec]
  have ht : Aᵀ = A := by simpa using ha.isHermitian.eq
  have hs : w ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ v := by
    have hww := vecMul_transpose A w
    rw [ht, hw] at hww
    rw [dotProduct_mulVec, hww, dotProduct_comm]
  have h := ha.posSemidef.dotProduct_mulVec_nonneg (C • u - (u ⬝ᵥ v) • w)
  rw [star_trivial, mulVec_sub, mulVec_smul, mulVec_smul, hw] at h
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, hs, dotProduct_comm w v] at h
  change v ⬝ᵥ w ≤ C at hv
  apply le_of_mul_le_mul_left _ hc
  nlinarith only [h, mul_le_mul_of_nonneg_left hv (sq_nonneg (u ⬝ᵥ v))]

/-- Adding a positive semidefinite matrix preserves leverage and evaluation control. -/
theorem preserve_cap (A B : Matrix (Fin d) (Fin d) ℝ) (ha : A.PosDef)
    (hba : (B-A).PosSemidef) (v u : Fin d → ℝ) (C : ℝ) (hc : 0 < C)
    (hv : v ⬝ᵥ (A⁻¹ *ᵥ v) ≤ C) :
    v ⬝ᵥ (B⁻¹ *ᵥ v) ≤ C ∧ (u ⬝ᵥ v)^2 ≤ C * (u ⬝ᵥ (B *ᵥ u)) := by
  have hb : B.PosDef := by simpa only [add_sub_cancel] using ha.add_posSemidef hba
  have h (z : Fin d → ℝ) : (z ⬝ᵥ v)^2 ≤ C * (z ⬝ᵥ (B *ᵥ z)) := by
    have ht := hba.dotProduct_mulVec_nonneg z
    rw [star_trivial, sub_mulVec, dotProduct_sub] at ht
    exact (evaluation_cap A ha v z C hc hv).trans
      (mul_le_mul_of_nonneg_left (sub_nonneg.mp ht) hc.le)
  refine ⟨?_,h u⟩
  have hz := h (B⁻¹ *ᵥ v)
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb.det_pos.ne'),
    one_mulVec, dotProduct_comm (B⁻¹ *ᵥ v) v] at hz
  by_contra! hbad
  nlinarith

/-- The excess over the planned moment is a nonnegative combination of outer products. -/
theorem dominates (φ : X → Fin d → ℝ) (s : Finset X) (p : X → ℝ) (N : ℕ)
    (hN : 0 < N) (hn : 0 < quota s p N)
    (a : Fin (quota s p N) → X) (ha : allocations s p N a) :
    (((quota s p N : ℝ)/N) • moment (φ ∘ a) -
      ∑ z ∈ s, p z • vecMulVec (φ z) (φ z)).PosSemidef := by
  let w := fun z => (⌈(N:ℝ) * p z⌉₊ : ℝ) / N
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hn' : 0 < (quota s p N:ℝ) := by exact_mod_cast hn
  have hM : ((quota s p N : ℝ)/N) • moment (φ ∘ a) =
      ∑ z ∈ s, w z • vecMulVec (φ z) (φ z) := by
    rw [moment, smul_smul, show ((quota s p N : ℝ)/N)*(quota s p N:ℝ)⁻¹ =
      (N:ℝ)⁻¹ by field_simp]
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.sum_apply]
    change (N:ℝ)⁻¹ * (∑ k, φ (a k) i * φ (a k) j) = _
    rw [ha (fun z => φ z i * φ z j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [w, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hM, ← Finset.sum_sub_distrib]
  apply posSemidef_sum
  intro z _
  rw [← sub_smul]
  have h : (vecMulVec (φ z) (φ z)).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star (φ z)
  exact h.smul (sub_nonneg.mpr ((le_div_iff₀ hN').mpr
    ((mul_comm _ _).le.trans (Nat.le_ceil _))))

/-- Deterministic allocation, matrix comparison and prediction conversion in Theorem 3.2. -/
theorem calibration :
  ∀ {X : Type*} {d : ℕ} [NeZero d] (φ : X → Fin d → ℝ) (s : Finset X)
    (p : X → ℝ) (N : ℕ), 0 < N → validPlan φ s p →
    let n := quota s p N
    N ≤ n ∧ n ≤ N + d*(d+1)/2 ∧
    (∃ a, allocations s p N a) ∧
    ∀ a, allocations s p N a →
      let x := φ ∘ a
      let B := ((n:ℝ)/N) • moment x
      let M := ∑ z ∈ s, p z • vecMulVec (φ z) (φ z)
      (B-M).PosSemidef ∧ (moment x).PosDef ∧
      (∀ z, φ z ⬝ᵥ (B⁻¹ *ᵥ φ z) ≤ (d:ℝ)) ∧
      (∀ y θ z, ((estimate x y - θ) ⬝ᵥ φ z)^2 ≤ (d:ℝ) * ((n:ℝ)/N) * loss x θ y) := by
  intro X d _ φ s p N hN hplan n
  obtain ⟨hcard,hp,hs,hm,hv⟩ := hplan
  obtain ⟨lo,hi⟩ := quota_bounds s p N hp hs
  have hn := hN.trans_le lo
  refine ⟨lo,hi.trans (Nat.add_le_add_left hcard _),enumerate_rows s p N,?_⟩
  intro a ha x B M
  have hd : (B-M).PosSemidef := dominates φ s p N hN hn a ha
  change M.PosDef at hm
  have hb : B.PosDef := by simpa only [add_sub_cancel] using hm.add_posSemidef hd
  have hx : (moment x).PosDef := by
    have h : 0 < (n:ℝ)/N := by unfold n; positivity
    have he := hb.smul (inv_pos.mpr h)
    unfold B at he
    rwa [inv_smul_smul₀ h.ne'] at he
  have hC : 0 < (d:ℝ) := by exact_mod_cast (NeZero.pos d)
  refine ⟨hd, hx, fun z => (preserve_cap M B hm hd _ 0 _ hC (hv z)).1, ?_⟩
  intro y θ z
  have h := (preserve_cap M B hm hd _ (estimate x y - θ) _ hC (hv z)).2
  unfold B at h
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc] at h
  exact h

/-- When the spanning image is compact, obtain the design from the repaired existence lemma. -/
theorem compact_allocation {X : Type*} {d : ℕ} [NeZero d] (φ : X → Fin d → ℝ)
    (hk : IsCompact (Set.range φ)) (hs : Submodule.span ℝ (Set.range φ) = ⊤)
    (N : ℕ) (hN : 0 < N) :
    ∃ s p, validPlan φ s p ∧ ∃ a, allocations s p N a ∧
      (moment (φ ∘ a)).PosDef ∧ (∀ y θ z,
        ((estimate (φ ∘ a) y - θ) ⬝ᵥ φ z)^2 ≤
          (d:ℝ) * ((quota s p N:ℝ)/N) * loss (φ ∘ a) θ y) := by
  obtain ⟨s,p,h⟩ := ExperimentDesign.compact_design φ hk hs
  obtain ⟨_,_,⟨a,ha⟩,hall⟩ := calibration φ s p N hN h
  exact ⟨s,p,h,a,ha,(hall a ha).2.1,(hall a ha).2.2.2⟩

/-- A single fixed design gives a simultaneous error bound over all features at the nominal rate. -/
theorem uniform_fit :
  ∀ {X Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} [NeZero d] (φ : X → Fin d → ℝ) (s : Finset X)
    (p : X → ℝ) (N : ℕ) (a : Fin (quota s p N) → X)
    (θ : Fin d → ℝ) (ξ : Fin (quota s p N) → Ω → ℝ) (σ : ℝ≥0) (δ : ℝ),
    0 < N → validPlan φ s p → allocations s p N a →
    iIndepFun ξ μ → (∀ i, HasSubgaussianMGF (ξ i) (σ ^ 2) μ) →
    0 < δ → δ < 1 →
    1 - δ ≤ μ.real {ω |
      let x := φ ∘ a
      let y := fun i => θ ⬝ᵥ x i + ξ i ω
      ∀ z, ((estimate x y - θ) ⬝ᵥ φ z)^2 ≤
        (d:ℝ) * (σ:ℝ)^2 * (Real.sqrt d + Real.sqrt (2 * Real.log (1/δ)))^2 / N} := by
  intro X Ω _ μ _ d _ φ s p N a θ ξ σ δ hN hp ha hi hs hδ hd
  obtain ⟨lo,_,_,hall⟩ := calibration φ s p N hN hp
  have hn := hN.trans_le lo
  haveI : NeZero (quota s p N) := ⟨hn.ne'⟩
  obtain ⟨_,hG,_,hbound⟩ := hall a ha
  apply (fixed_design μ (φ ∘ a) θ ξ σ δ hG.isUnit hi hs hδ hd).trans
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω z
  have hu : 0 < Real.log (1/δ) := Real.log_pos ((one_lt_div hδ).mpr hd)
  have he : (Real.sqrt d + Real.sqrt (2 * Real.log (1/δ)))^2 =
      (d:ℝ) + 2 * Real.sqrt (2 * d * Real.log (1/δ)) + 2 * Real.log (1/δ) := by
    have eq : Real.sqrt (2*d*Real.log (1/δ)) =
        Real.sqrt d * Real.sqrt (2 * Real.log (1/δ)) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg d)]; congr 1; ring
    rw [eq, add_sq, Real.sq_sqrt (Nat.cast_nonneg d), Real.sq_sqrt (by positivity)]
    ring
  simp only [Set.mem_setOf_eq] at hω
  refine (hbound _ θ z).trans <| (mul_le_mul_of_nonneg_left hω.2 (by positivity)).trans ?_
  rw [← he]
  have hn' : (quota s p N:ℝ) ≠ 0 := by positivity
  apply le_of_eq
  field_simp

end BanditRLProof.FixedRegression

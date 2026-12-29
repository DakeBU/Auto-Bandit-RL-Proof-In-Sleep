import BanditRLProof.RL.LinearResidual
import BanditRLProof.RL.PrefixConfidence
import BanditRLProof.RL.OptimisticCover
import BanditRLProof.RL.UniformNet

/-!
Agarwal et al., June 27, 2026. Corollary A.17, pp. 195–196. The exact finite-sample statements for one
stage, with the fixed-offset extension, attained maxima and standard Borel probability.
The asymptotic comment requires separate control of the regularizer.
-/

open MeasureTheory ProbabilityTheory Metric Set Matrix BanditRLProof.OFUL
open BanditRLProof.RL.Covering
open scoped NNReal ENNReal

noncomputable section

namespace BanditRLProof.RL.StageConfidence

/-- The internal net radius for an episode budget K of at least two. -/
def scale (K : ℕ) : ℝ≥0 := ⟨1 / Real.sqrt K, by positivity⟩

theorem minimum_net {T : Type*} [PseudoMetricSpace T] (C : Set T) (r : ℝ≥0)
    (hp : 0 < coveringNumber r C) (hf : coveringNumber r C ≠ ⊤) :
    ∃ N : Finset T, N.Nonempty ∧ (N : Set T) ⊆ C ∧ IsCover r C (N : Set T) ∧
      N.card = (coveringNumber r C).toNat := by
  obtain ⟨U,hu,hfin,hcover,hcard⟩ := Metric.exists_set_encard_eq_coveringNumber hf
  let N := hfin.toFinset
  have hn : (N : Set T) = U := hfin.coe_toFinset
  have he : (N.card : ℕ∞) = coveringNumber r C := by
    rw [← Set.encard_coe_eq_coe_finsetCard,hn,hcard]
  refine ⟨N,Finset.card_pos.mp ?_,by rwa [hn],by rwa [hn],by rw [← he];simp⟩
  rw [← he] at hp
  exact_mod_cast hp

theorem scale_bounds (K : ℕ) (hK : 2 ≤ K) : 0 < scale K ∧ scale K ≤ 1 := by
  have hk : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hs : 1 ≤ Real.sqrt K := by simpa using Real.sqrt_le_sqrt hk
  change 0 < 1 / Real.sqrt K ∧ 1 / Real.sqrt K ≤ 1
  exact ⟨by positivity, (div_le_one (by positivity)).mpr hs⟩

theorem entropy_scale (d K : ℕ) (L B l : ℝ) (hK : 2 ≤ K) (hl : 1 ≤ l) :
    d * Real.log (1 + 6 * L / (scale K : ℝ)) +
      Real.log (1 + 6 * B / (Real.sqrt l * (scale K : ℝ))) +
      ((d : ℝ) * (d + 1) / 2) *
        Real.log (1 + 18 * B^2 * Real.sqrt d / (l * (scale K : ℝ)^2)) =
    d * Real.log (1 + 6 * L * Real.sqrt K) +
      Real.log (1 + 6 * B * Real.sqrt K / Real.sqrt l) +
      ((d : ℝ) * (d + 1) / 2) *
        Real.log (1 + 18 * B^2 * Real.sqrt d * K / l) := by
  have hk : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hl' := zero_lt_one.trans_le hl
  have h1 : (scale K : ℝ) = 1 / Real.sqrt K := rfl
  have h2 : (scale K : ℝ)^2 = 1 / K := by
    rw [h1,div_pow,one_pow,Real.sq_sqrt hk.le]
  rw [h2,h1,show 6 * L / (1 / Real.sqrt K) = 6 * L * Real.sqrt K by field_simp,
    show 6 * B / (Real.sqrt l * (1 / Real.sqrt K)) = 6 * B * Real.sqrt K / Real.sqrt l by
      field_simp,
    show 18 * B^2 * Real.sqrt d / (l * (1 / K)) = 18 * B^2 * Real.sqrt d * K / l by
      field_simp]

theorem stage_confidence :
  ∀ {Ω S A : Type*} [m : MeasurableSpace Ω] [StandardBorelSpace Ω]
    [TopologicalSpace S] [DiscreteTopology S] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {d : ℕ} (F : Filtration ℕ m) (φ : S → A → EuclideanSpace ℝ (Fin d))
    (v : S → A → ℝ) (L B l H p : ℝ) (K : ℕ)
    (s : ℕ → Ω → S) (a : ℕ → Ω → A) (y : ℕ → Ω → S)
    (u : BoundedContinuousFunction S ℝ → Fin d → ℝ),
    0 < d → 2 ≤ K → 1 ≤ l → 1 ≤ H → 0 < L → 0 < B → 0 < p → p < 1 →
    (∀ b c, ‖φ b c‖ ≤ 1) →
    (∀ (q : EuclideanSpace ℝ (Fin d)) (b : ℝ) (V : Matrix (Fin d) (Fin d) ℝ),
      ‖q‖ ≤ L → b ∈ Icc 0 B → (V - Matrix.scalar (Fin d) l).PosSemidef →
      ∀ t, ∃ r : ℝ, IsGreatest (range fun c => v t c + optimisticScore q V b (φ t c)) r) →
    let C := valueSet φ v L B l H
    let x := fun i w => (φ (s i w) (a i w)).ofLp
    (∀ i j, StronglyMeasurable[F i] (fun w => x i w j)) →
    (∀ f ∈ C, ∀ i, StronglyMeasurable[F (i+1)] (fun w => f (y i w))) →
    (∀ f ∈ C, euclideanLength (u f) ≤ H * Real.sqrt d ∧
      ∀ i, μ[fun w => f (y i w) | F i] =ᵐ[μ] fun w => u f ⬝ᵥ x i w) →
    let N := coveringNumber (scale K) C
    0 < N ∧ N ≠ ⊤ ∧
    Real.log (N.toNat : ℝ) ≤
      d * Real.log (1 + 6 * L * Real.sqrt K) +
      Real.log (1 + 6 * B * Real.sqrt K / Real.sqrt l) +
      ((d : ℝ) * (d + 1) / 2) *
        Real.log (1 + 18 * B^2 * Real.sqrt d * K / l) ∧
    ∃ E : Set Ω, MeasurableSet E ∧ ENNReal.ofReal (1-p) ≤ μ E ∧
    ∀ w ∈ E, ∀ n : ℕ, n ≤ K → ∀ f ∈ C, ∀ t c,
      let V := Matrix.scalar (Fin d) l
      let M := V + finiteHorizonFeatureGram x n w
      let est := finiteHorizonRidgeEstimate V x (fun i z => f (y i z)) n w
      |est ⬝ᵥ (φ t c).ofLp - u f ⬝ᵥ (φ t c).ofLp| ≤
        radius d K l H p N.toNat * confidenceWidth M (φ t c).ofLp := by
  intro Ω S A m std top disc μ prob d F φ v L B l H p K s a y u
    hd hK hl hH hL hB hp hp' hφ hmax C x hx hy hu N
  have hl' := zero_lt_one.trans_le hl
  have hH' := zero_lt_one.trans_le hH
  obtain ⟨hr,hr'⟩ := scale_bounds K hK
  obtain ⟨hpos,hfin,hlog⟩ := value_cover φ v L B l H hφ hL hB hl' hH hmax (scale K) hr hr'
  refine ⟨hpos,hfin,hlog.trans_eq (entropy_scale d K L B l hK hl),?_⟩
  obtain ⟨T,ht,hsub,hcov,hcard⟩ := minimum_net C (scale K) hpos hfin
  have hval : ∀ f ∈ C, ∀ t, f t ∈ Icc 0 H := by
    rintro f ⟨q,b,V,_,_,_,hf⟩ t
    obtain ⟨r,_,he⟩ := hf t
    rw [he]
    exact ⟨le_min hH'.le (le_max_left _ _),min_le_left _ _⟩
  let e := fun f : BoundedContinuousFunction S ℝ => fun i w => f (y i w) - u f ⬝ᵥ x i w
  obtain ⟨he,hdist⟩ := residual_control μ F x y C u H hH'.le hval hx hy
    (fun f hf => (hu f hf).2)
  obtain ⟨E,hE,hpe,hscore⟩ := UniformNoise.simultaneous μ F x C T e l H p (scale K)
    hd hl' hH' hp hp' hr hr' ht hsub hcov hx he hdist
  refine ⟨E,hE,hpe,?_⟩
  intro w hw n hn f hf t c V M est
  have hx' (i : ℕ) (_ : i < n) : euclideanLength (x i w) ≤ 1 := by
    have hlen (b : EuclideanSpace ℝ (Fin d)) : euclideanLength b.ofLp = ‖b‖ := by
      rw [euclideanLength,PiLp.norm_eq_of_L2]
      simp [dotProduct,Real.norm_eq_abs,pow_two]
    exact (hlen _).trans_le (hφ _ _)
  have hdef (i : ℕ) (_ : i < n) : f (y i w) = u f ⬝ᵥ x i w + e f i w := by
    unfold e
    rw [add_sub_cancel]
  have ht' : (1:ℝ) ≤ T.card := by exact_mod_cast Finset.card_pos.mpr ht
  have h := prefix_confidence K l H p T.card (u f) x (fun i z => f (y i z)) (e f)
    n w hd hK hl hH' hp hp' ht' hn (hu f hf).1 hx' hdef (hscore w hw n f hf) (φ t c).ofLp
  rw [hcard] at h
  exact h

end BanditRLProof.RL.StageConfidence

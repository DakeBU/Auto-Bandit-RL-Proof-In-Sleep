import BanditRLProof.OFULFiniteActionOptimism

/-!
Agarwal et al., June 27, 2026, Section 5.2, p. 67. Deterministic LinUCB on a nonempty compact action set.
A single selection rule across histories gives a causal trajectory for every reward map.
-/

open MeasureTheory Matrix BanditRLProof.OFUL

noncomputable section

namespace BanditRLProof.RL.LinUCB

/-- Algorithm 5 in prefix form. The action at index t uses exactly t earlier observations. -/
def follows {d : ℕ} (D : Set (Fin d → ℝ)) (l : ℝ) (b : ℕ → ℝ)
    (x : ℕ → Fin d → ℝ) (r : ℕ → ℝ) : Prop :=
  ∀ t : ℕ, x t ∈ D ∧
    IsMaxOn (optimisticScore
      (finiteHorizonRidgeEstimate (Matrix.scalar (Fin d) l)
        (fun i (_ : Unit) => x i) (fun i (_ : Unit) => r i) t ())
      (regularizedPrefixFeatureGram l x t) (Real.sqrt (b t))) D (x t)

/-- Unaveraged sum of squared residuals plus the squared Euclidean penalty. -/
def ridgeLoss {d : ℕ} (l : ℝ) (x : ℕ → Fin d → ℝ) (r : ℕ → ℝ)
    (t : ℕ) (u : Fin d → ℝ) : ℝ :=
  (∑ i ∈ Finset.range t, (r i - x i ⬝ᵥ u)^2) + l * ∑ j, (u j)^2

theorem ridge_expand {d : ℕ} (l : ℝ) (x : ℕ → Fin d → ℝ) (r : ℕ → ℝ)
    (t : ℕ) (u : Fin d → ℝ) :
    ridgeLoss l x r t u =
      (∑ i ∈ Finset.range t, r i ^ 2) - 2 * (u ⬝ᵥ
        finiteHorizonResponseVector (fun i (_ : Unit) => x i) (fun i (_ : Unit) => r i) t ()) +
      u ⬝ᵥ (regularizedPrefixFeatureGram l x t *ᵥ u) := by
  have hz : u ⬝ᵥ finiteHorizonResponseVector (fun i (_ : Unit) => x i)
      (fun i (_ : Unit) => r i) t () = ∑ i ∈ Finset.range t, r i * (x i ⬝ᵥ u) := by
    simp only [finiteHorizonResponseVector, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hz, dotProduct_mulVec_eq_quadraticForm, regularizedPrefixFeatureGram_quadraticForm_eq_sum_sq]
  simp only [ridgeLoss, sub_sq, dotProduct, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_assoc, ← Finset.mul_sum]
  ring

theorem square_gap {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (hp : V.PosDef)
    (z u : Fin d → ℝ) :
    let m := V⁻¹ *ᵥ z
    u ⬝ᵥ (V *ᵥ u) - 2 * (u ⬝ᵥ z) - (m ⬝ᵥ (V *ᵥ m) - 2 * (m ⬝ᵥ z)) =
      (u-m) ⬝ᵥ (V *ᵥ (u-m)) := by
  intro m
  have he : V *ᵥ m = z := posDef_mulVec_nonsingInv_mulVec V hp z
  have hs : Vᵀ = V := by
    ext i j
    simpa using congrFun (congrFun (show Vᴴ = V from hp.isHermitian) i) j
  have hc : m ⬝ᵥ (V *ᵥ u) = u ⬝ᵥ z := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs, he, dotProduct_comm]
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hc, he]
  ring

theorem unique_ridge :
  ∀ {d : ℕ} (l : ℝ) (x : ℕ → Fin d → ℝ) (r : ℕ → ℝ) (t : ℕ), 0 < l →
    (regularizedPrefixFeatureGram l x t).PosDef ∧
    ∀ u : Fin d → ℝ, (∀ v, ridgeLoss l x r t u ≤ ridgeLoss l x r t v) ↔
      u = finiteHorizonRidgeEstimate (Matrix.scalar (Fin d) l)
        (fun i (_ : Unit) => x i) (fun i (_ : Unit) => r i) t () := by
  intro d l x r t hl
  let V := regularizedPrefixFeatureGram l x t
  let z := finiteHorizonResponseVector (fun i (_ : Unit) => x i) (fun i (_ : Unit) => r i) t ()
  let m := V⁻¹ *ᵥ z
  have hp : V.PosDef := regularizedPrefixFeatureGram_posDef l hl x t
  have strict (u : Fin d → ℝ) (hu : u ≠ m) : ridgeLoss l x r t m < ridgeLoss l x r t u := by
    have pos : 0 < (u-m) ⬝ᵥ (V *ᵥ (u-m)) := by
      have h := hp.dotProduct_mulVec_pos (sub_ne_zero.mpr hu)
      have hstar : star (u-m) = u-m := by ext j; simp
      rwa [hstar] at h
    have eq := square_gap V hp z u
    change u ⬝ᵥ (V *ᵥ u) - 2 * (u ⬝ᵥ z) - (m ⬝ᵥ (V *ᵥ m) - 2 * (m ⬝ᵥ z)) = _ at eq
    rw [ridge_expand, ridge_expand]
    change (∑ i ∈ Finset.range t, r i ^ 2) - 2 * (m ⬝ᵥ z) + m ⬝ᵥ (V *ᵥ m) <
      (∑ i ∈ Finset.range t, r i ^ 2) - 2 * (u ⬝ᵥ z) + u ⬝ᵥ (V *ᵥ u)
    linarith only [eq,pos]
  refine ⟨hp,?_⟩
  intro u
  change (∀ v, ridgeLoss l x r t u ≤ ridgeLoss l x r t v) ↔ u = m
  constructor
  · intro h
    by_contra hn
    exact (not_le.mpr (strict u hn)) (h m)
  · intro hu v
    rw [hu]
    by_cases hv : v = m
    · exact le_of_eq (congrArg (ridgeLoss l x r t) hv.symm)
    · exact (strict v hv).le

theorem maximum_exists :
  ∀ {d : ℕ} (D : Set (Fin d → ℝ)), IsCompact D → D.Nonempty →
    ∀ (V : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) (u : ℝ),
      ∃ a ∈ D, IsMaxOn (optimisticScore (V⁻¹ *ᵥ z) V (Real.sqrt u)) D a := by
  intro d D hc he V z u
  apply hc.exists_isMaxOn he
  apply Continuous.continuousOn
  unfold optimisticScore linearValue confidenceWidth
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

theorem causal_policy :
  ∀ {d : ℕ} (D : Set (Fin d → ℝ)), IsCompact D → D.Nonempty →
    ∀ (l : ℝ) (b : ℕ → ℝ), 0 < l → (∀ t, 0 ≤ b t) →
    ∃ play : (ℕ → (Fin d → ℝ) → ℝ) → ℕ → Fin d → ℝ,
      (∀ f, follows D l b (play f) (fun t => f t (play f t))) ∧
      ∀ f g t, (∀ i, i < t → f i (play f i) = g i (play g i)) → play f t = play g t := by
  intro d D hc he l b _ _
  choose pick hpick using maximum_exists D hc he
  let state (f : ℕ → (Fin d → ℝ) → ℝ) : ℕ → Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) :=
    Nat.rec (motive := fun _ => Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ))
      (Matrix.scalar (Fin d) l, 0)
      (fun t p =>
        let a := pick p.1 p.2 (b t)
        (p.1 + rankOneGram a, p.2 + f t a • a))
  let play (f : ℕ → (Fin d → ℝ) → ℝ) (t : ℕ) :=
    pick (state f t).1 (state f t).2 (b t)
  have update (f : ℕ → (Fin d → ℝ) → ℝ) (t : ℕ) :
      state f (t+1) = ((state f t).1 + rankOneGram (play f t),
        (state f t).2 + f t (play f t) • play f t) := by rfl
  refine ⟨play, ?_, ?_⟩
  · intro f t
    have hV : (state f t).1 = regularizedPrefixFeatureGram l (play f) t := by
      induction t with
      | zero => rw [regularizedPrefixFeatureGram_zero]; rfl
      | succ t ih =>
        rw [update, regularizedPrefixFeatureGram_succ]
        exact congrArg (· + rankOneGram (play f t)) ih
    have hz : (state f t).2 = finiteHorizonResponseVector
        (fun i (_ : Unit) => play f i) (fun i (_ : Unit) => f i (play f i)) t () := by
      clear hV
      induction t with
      | zero =>
        change (0 : Fin d → ℝ) = _
        ext j
        simp [finiteHorizonResponseVector]
      | succ t ih =>
        rw [update]
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih,
          finiteHorizonResponseVector, Finset.sum_range_succ]
        ring
    change _ ∧ IsMaxOn (optimisticScore ((regularizedPrefixFeatureGram l (play f) t)⁻¹ *ᵥ
      finiteHorizonResponseVector (fun i (_ : Unit) => play f i)
        (fun i (_ : Unit) => f i (play f i)) t ()) _ _) _ _
    rw [← hV, ← hz]
    exact hpick (state f t).1 (state f t).2 (b t)
  · intro f g t h
    have same : state f t = state g t := by
      induction t with
      | zero => rfl
      | succ t ih =>
        have eq := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
        have ha : play f t = play g t := by unfold play; rw [eq]
        rw [update, update, h t t.lt_succ_self, eq, ha]
    unfold play
    rw [same]

end BanditRLProof.RL.LinUCB

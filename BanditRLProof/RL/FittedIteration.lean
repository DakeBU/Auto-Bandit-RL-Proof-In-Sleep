import BanditRLProof.RL.FixedRegression
import BanditRLProof.RL.StageSelection
/-!
Agarwal et al., June 27, 2026, Algorithm 1, printed p. 39.
Use a least squares minimizer at each date, including rank-deficient
designs. Positive sample counts and invertible moments give a unique
update. The deterministic algorithm does not prescribe a sampling law.
-/

open Matrix
namespace BanditRLProof.FixedRegression
variable {d n : ℕ} {S A : Type*}

/-- Unscaled sum of squared prediction residuals for a single stage. -/
noncomputable def objective (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (w : Fin d → ℝ) : ℝ := ∑ i, (w ⬝ᵥ x i - y i)^2

/-- Observed state-action pairs, immediate rewards and successor states at a date. -/
structure Batch (S A : Type*) (n : ℕ) where
  pair : Fin n → S × A
  reward : Fin n → ℝ
  next : Fin n → S

/-- Evaluate one linear action-value table. -/
noncomputable def table (φ : S × A → Fin d → ℝ) (w : Fin d → ℝ) (z : S × A) :=
  w ⬝ᵥ φ z

/-- Back up the next fitted envelope at the sampled successors. -/
noncomputable def targets (φ : S × A → Fin d → ℝ) (B : Batch S A n)
    (w : Fin d → ℝ) (i : Fin n) :=
  B.reward i + StageControl.envelope (table φ w) (B.next i)

/-- A sequence of exact least squares minimizers with zero terminal coefficient. -/
def follows {m : ℕ → ℕ} (H : ℕ) (φ : S × A → Fin d → ℝ)
    (D : ∀ h, Batch S A (m h)) (w : ℕ → Fin d → ℝ) : Prop :=
  w H = 0 ∧ ∀ h < H, IsMinOn
    (objective (φ ∘ (D h).pair) (targets φ (D h) (w (h+1)))) Set.univ (w h)

set_option maxHeartbeats 600000 in
/-- Project onto the finite-dimensional space of prediction vectors, even for singular designs. -/
theorem fit_exists (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ) :
    ∃ w, IsMinOn (objective x y) Set.univ w := by
  let T : (Fin d → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := {
    toFun := fun w => WithLp.toLp 2 (fun i => w ⬝ᵥ x i)
    map_add' := by
      intro u v
      ext i
      exact add_dotProduct u v (x i)
    map_smul' := by
      intro c v
      ext i
      exact smul_dotProduct c v (x i) }
  let b : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
  have eq (w : Fin d → ℝ) : objective x y w = ‖b - T w‖^2 := by
    rw [norm_sub_rev, EuclideanSpace.norm_sq_eq]
    unfold objective
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    rfl
  obtain ⟨_,⟨w,rfl⟩,hw⟩ := T.range.exists_norm_eq_iInf_of_complete_subspace
    T.range.closed_of_finiteDimensional.isComplete b
  refine ⟨w, ?_⟩
  intro v _
  change objective x y w ≤ objective x y v
  rw [eq, eq]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [hw]
  exact ciInf_le (f := fun a : (T.range : Set _) => ‖b - a.val‖)
    ⟨0, by rintro _ ⟨u,rfl⟩; exact norm_nonneg _⟩ ⟨T v,v,rfl⟩

/-- The normalized increase in loss equals the prediction distance from the fitted coefficients. -/
theorem pythagoras (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (hx : IsUnit (moment x)) (w : Fin d → ℝ) :
    (n:ℝ)⁻¹ * objective x y w = (n:ℝ)⁻¹ * objective x y (estimate x y) +
      (w-estimate x y) ⬝ᵥ (moment x *ᵥ (w-estimate x y)) := by
  let u := estimate x y
  let e := w-u
  have hn : moment x *ᵥ u = cross x y := by
    unfold u estimate
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hx), one_mulVec]
  have hz : (n:ℝ)⁻¹ * ∑ i, (e ⬝ᵥ x i) * (u ⬝ᵥ x i - y i) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [mul_sub, ← gram_pair, hn, cross, dotProduct_smul, smul_eq_mul, dotProduct_sum]
    apply sub_eq_zero.mpr
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_smul, smul_eq_mul, mul_comm]
  change (n:ℝ)⁻¹ * objective x y w = (n:ℝ)⁻¹ * objective x y u + e ⬝ᵥ (moment x *ᵥ e)
  have h (i) : (w ⬝ᵥ x i - y i)^2 =
      (u ⬝ᵥ x i - y i)^2 + (e ⬝ᵥ x i)*(e ⬝ᵥ x i) +
      2*((e ⬝ᵥ x i)*(u ⬝ᵥ x i - y i)) := by
    unfold e
    rw [sub_dotProduct]
    ring
  unfold objective
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, gram_pair]
  linarith only [hz]

/-- In the invertible case the normalized normal equations characterize the unique minimizer. -/
theorem fit_iff (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ) (hn : 0 < n)
    (hx : IsUnit (moment x)) (w : Fin d → ℝ) :
    IsMinOn (objective x y) Set.univ w ↔ w = estimate x y := by
  have hp := gram_pd x hx
  have hpos : 0 < (n:ℝ)⁻¹ := by positivity
  constructor
  · intro hm
    by_contra he
    have h := hp.dotProduct_mulVec_pos (sub_ne_zero.mpr he)
    rw [star_trivial] at h
    have hh : objective x y w ≤ objective x y (estimate x y) := hm (Set.mem_univ _)
    linarith only [h, mul_le_mul_of_nonneg_left hh hpos.le, pythagoras x y hx w]
  · rintro rfl v _
    have h := hp.posSemidef.dotProduct_mulVec_nonneg (v - estimate x y)
    rw [star_trivial] at h
    change objective x y (estimate x y) ≤ objective x y v
    apply le_of_mul_le_mul_left _ hpos
    rw [pythagoras x y hx v]
    exact le_add_of_nonneg_right h

/-- Advance the recursion by one remaining decision, starting from a zero terminal vector. -/
noncomputable def reverseFit (H : ℕ) (F : ℕ → (Fin d → ℝ) → Fin d → ℝ) :
    ℕ → Fin d → ℝ
  | 0 => 0
  | k+1 => F (H-1-k) (reverseFit H F k)

/-- Read coefficients using the calendar date. -/
noncomputable def datedFit (H : ℕ) (F : ℕ → (Fin d → ℝ) → Fin d → ℝ) (h : ℕ) :=
  reverseFit H F (H-h)

/-- Translate the reverse recursion to a step from the next calendar date. -/
theorem datedFit_step (H : ℕ) (F : ℕ → (Fin d → ℝ) → Fin d → ℝ) {h : ℕ} (hh : h < H) :
    datedFit H F h = F h (datedFit H F (h+1)) := by
  unfold datedFit
  rw [show H-h = H-(h+1)+1 by omega, reverseFit, show H-1-(H-(h+1)) = h by omega]

/-- Any family of exact one-step solvers generates a valid backwards fit. -/
theorem follows_of_min {m : ℕ → ℕ} (H : ℕ) (φ : S × A → Fin d → ℝ)
    (D : ∀ h, Batch S A (m h)) (F : ℕ → (Fin d → ℝ) → Fin d → ℝ)
    (hf : ∀ h < H, ∀ u, IsMinOn
      (objective (φ ∘ (D h).pair) (targets φ (D h) u)) Set.univ (F h u)) :
    follows H φ D (datedFit H F) := by
  refine ⟨by simp [datedFit, reverseFit], ?_⟩
  intro h hh
  rw [datedFit_step _ _ hh]
  exact hf h hh _

/-- Select a measurable greedy policy for any sequence of coefficients. -/
theorem greedy_tables [MeasurableSpace S] [MeasurableSpace A] [Nonempty A] [Finite A]
    (φ : S × A → Fin d → ℝ) (hφ : Measurable φ) (w : ℕ → Fin d → ℝ) :
    ∃ f : ℕ → S → A, (∀ h, Measurable (f h)) ∧
      ∀ h s a, table φ (w h) (s,a) ≤ table φ (w h) (s,f h s) := by
  classical
  letI := Fintype.ofFinite A
  have aux (h : ℕ) : ∃ f : S → A, Measurable f ∧
      ∀ s a, table φ (w h) (s,a) ≤ table φ (w h) (s,f s) := by
    have hm : Measurable (table φ (w h)) := by
      unfold table dotProduct
      fun_prop
    apply StageControl.measurable_choice
      (fun s b => ∀ a, table φ (w h) (s,a) ≤ table φ (w h) (s,b))
    · intro b
      rw [Set.setOf_forall]
      exact MeasurableSet.iInter fun a => measurableSet_le
        (hm.comp measurable_prodMk_right) (hm.comp measurable_prodMk_right)
    · intro s
      obtain ⟨b,_,hb⟩ := Finset.exists_max_image Finset.univ
        (fun a => table φ (w h) (s,a)) Finset.univ_nonempty
      exact ⟨b, fun a => hb a (Finset.mem_univ a)⟩
  choose f hf ht using aux
  exact ⟨f,hf,ht⟩

/-- One update exists in all cases. The inverse formula is conditional on an invertible moment. -/
theorem least_squares :
  ∀ {d n : ℕ} (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ),
    (∃ w, IsMinOn (objective x y) Set.univ w) ∧
    (0 < n → IsUnit (moment x) →
      ∀ w, IsMinOn (objective x y) Set.univ w ↔ w = estimate x y) := by
  intro d n x y
  exact ⟨fit_exists x y, fit_iff x y⟩

/-- In the full-rank case the recursion uses the same estimator as the statistical theorem. -/
theorem inverse_run {m : ℕ → ℕ} (H : ℕ) (φ : S × A → Fin d → ℝ)
    (D : ∀ h, Batch S A (m h))
    (hx : ∀ h < H, 0 < m h ∧ IsUnit (moment (φ ∘ (D h).pair)))
    (w : ℕ → Fin d → ℝ) :
    follows H φ D w ↔ w H = 0 ∧ ∀ h < H, w h =
      estimate (φ ∘ (D h).pair) (targets φ (D h) (w (h+1))) := by
  exact and_congr_right' (forall_congr' fun h => forall_congr' fun hh =>
    fit_iff _ _ (hx h hh).1 (hx h hh).2 _)

/-- Algorithm 1 has a valid trajectory, and every valid trajectory permits a measurable greedy policy. -/
theorem fitted :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A] [Finite A]
    {d : ℕ} {m : ℕ → ℕ} (H : ℕ) (φ : S × A → Fin d → ℝ)
    (D : ∀ h, Batch S A (m h)), Measurable φ →
    (∃ w, follows H φ D w) ∧
    (∀ w, follows H φ D w →
      (∀ z, table φ (w H) z = 0) ∧
      ∃ f : ℕ → S → A, (∀ h, Measurable (f h)) ∧
        ∀ h < H, ∀ s a, table φ (w h) (s,a) ≤ table φ (w h) (s,f h s)) := by
  intro S A _ _ _ _ d m H φ D hφ
  constructor
  · let F := fun h u => Classical.choose (fit_exists (φ ∘ (D h).pair) (targets φ (D h) u))
    exact ⟨datedFit H F, follows_of_min H φ D F (fun h _ u =>
      Classical.choose_spec (fit_exists (φ ∘ (D h).pair) (targets φ (D h) u)))⟩
  · intro w hw
    obtain ⟨f,hf,hg⟩ := greedy_tables φ hφ w
    exact ⟨fun z => by simp [table, hw.1], f,hf,fun h _ => hg h⟩

end BanditRLProof.FixedRegression

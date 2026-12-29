import BanditRLProof.RL.StageDates
/-!
Agarwal et al., June 27, 2026, Assumptions 3.11 and 3.12 and Lemma 3.14, pp. 46-50.
Uniform sampling misses the initial aggregate state but has isotropic
features. Compute policy values using the expected last reward. The
distribution of the sampled signs belongs to the statistical argument.
-/

open Matrix MeasureTheory ProbabilityTheory BanditRLProof.StageControl
namespace BanditRLProof.FixedRegression
section
variable {m : ℕ}

/-- The common labels for each layer. The left summand is the aggregate state. -/
abbrev Layer (m : ℕ) := Unit ⊕ Fin m

/-- A uniform choice of action and ordinary index generates the data input. -/
def observedInput (i : Bool × Fin m) : Layer m × Bool := (Sum.inr i.2,i.1)

/-- Ordinary pairs are basis vectors. The special state uses the normalized jump sum. -/
noncomputable def layerFeature (z : Layer m × Bool) (j : Bool × Fin m) : ℝ :=
  match z.1 with
  | Sum.inl _ => if j.1 then (Real.sqrt m)⁻¹ else 0
  | Sum.inr i => if j = (z.2,i) then 1 else 0

/-- Jump on true and keep the current label on false. -/
def layerStep (z : Layer m × Bool) : Layer m :=
  if z.2 then Sum.inl () else z.1

/-- The special value at date h, extended to t at the terminal index. -/
noncomputable def amplitude (m H : ℕ) (t : ℝ) (h : ℕ) :=
  t * Real.sqrt m ^ (H-h)

/-- The expected reward. In the last ordinary layer this is the mean of a random sign. -/
noncomputable def layerMean (H : ℕ) (t : ℝ) (h : ℕ) (z : Layer m × Bool) : ℝ :=
  match z.1 with
  | Sum.inl _ => amplitude m H t h - if h+1 < H then amplitude m H t (h+1) else 0
  | Sum.inr _ => if h+1 < H then 0 else t

/-- Mean rewards and deterministic transitions at every decision date. -/
def layerSpec (H : ℕ) (t : ℝ) (M : Model (Layer m) Bool) : Prop :=
  ∀ h < H, ∀ z, M.r h z = layerMean H t h z ∧
    M.P h z = Measure.dirac (layerStep z)

/-- At each remaining horizon the action law uses only the current state. -/
def stateOnly {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (π : Rule S A) : Prop :=
  ∀ k p q s, π.law k (p,s) = π.law k (q,s)

/-- For each state policy and decision date a single coefficient works at every prefix. -/
def policySpan {S A J : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype J]
    (M : Model S A) (H : ℕ) (φ : S × A → J → ℝ) : Prop :=
  ∀ π : Rule S A, stateOnly π → ∀ h < H, ∃ w : J → ℝ,
    ∀ p z, runQ (reverseData M H) π (H-h) p z = w ⬝ᵥ φ z

end

section
variable {m : ℕ}

/-- Every observed pair supplies one coordinate. -/
theorem observed_basis (i j : Bool × Fin m) :
    layerFeature (observedInput i) j = if j = i then 1 else 0 := by
  rfl

/-- At the special state only the jump coordinates contribute. -/
theorem special_dot (w : Bool × Fin m → ℝ) (a : Bool) :
    w ⬝ᵥ layerFeature (Sum.inl (),a) =
    (∑ i : Fin m, w (true,i)) * (Real.sqrt m)⁻¹ := by
  simp [dotProduct,Fintype.sum_prod_type,layerFeature,Finset.sum_mul]

/-- The feature matrix on the uniform support has identity Gram sum. -/
theorem observed_gram (m : ℕ) :
    (∑ i : Bool × Fin m, vecMulVec (layerFeature (observedInput i))
      (layerFeature (observedInput i))) = (1 : Matrix (Bool × Fin m) (Bool × Fin m) ℝ) := by
  ext i j
  simp [Matrix.sum_apply,vecMulVec_apply,observed_basis,Matrix.one_apply]

/-- Exact population coverage holds although the aggregate state has zero input mass. -/
theorem layer_coverage :
  ∀ (m : ℕ), 0 < m →
    (∀ z : Layer m × Bool, layerFeature z ⬝ᵥ layerFeature z = 1) ∧
    (∀ i : Bool × Fin m, (observedInput i).1 ≠ Sum.inl ()) ∧
    ((2*(m:ℝ))⁻¹ • ∑ i : Bool × Fin m,
      vecMulVec (layerFeature (observedInput i)) (layerFeature (observedInput i))) =
      (2*(m:ℝ))⁻¹ • (1 : Matrix (Bool × Fin m) (Bool × Fin m) ℝ) := by
  intro m hm
  refine ⟨?_,fun _ => by simp [observedInput],?_⟩
  · rintro ⟨(_ | i),a⟩
    · rw [special_dot]
      simp [layerFeature]
      have he := Real.sq_sqrt (show (0:ℝ) ≤ m by positivity)
      have hp : 0 < Real.sqrt m := by positivity
      field_simp
      nlinarith
    · change layerFeature (observedInput (a,i)) ⬝ᵥ layerFeature (observedInput (a,i)) = 1
      simp [dotProduct,observed_basis]
  · rw [observed_gram]
end

section
variable {m H : ℕ} {t : ℝ}

/-- The remaining amplification keeps the mean in the unit interval. -/
theorem amplitude_bounds (hm : 0 < m) (ht : t ∈ Set.Icc 0 ((Real.sqrt m)⁻¹ ^ H))
    (h : ℕ) : amplitude m H t h ∈ Set.Icc (0:ℝ) 1 := by
  have hs := Real.one_le_sqrt.mpr (by exact_mod_cast hm : (1:ℝ) ≤ m)
  unfold amplitude
  refine ⟨mul_nonneg ht.1 (by positivity),?_⟩
  calc
    _ ≤ (Real.sqrt m)⁻¹ ^ H * Real.sqrt m ^ H :=
      mul_le_mul ht.2 (pow_le_pow_right₀ hs (Nat.sub_le _ _)) (by positivity) (by positivity)
    _ = 1 := by rw [inv_pow,inv_mul_cancel₀ (by positivity)]

/-- The two adjacent amplitudes differ by one square-root factor. -/
theorem amplitude_step (m H : ℕ) (t : ℝ) {h : ℕ} (hh : h < H) :
    amplitude m H t h = amplitude m H t (h+1) * Real.sqrt m := by
  unfold amplitude
  rw [show H-h = H-(h+1)+1 by omega,pow_succ,mul_assoc]

/-- Both the jump-chain increment and the terminal mean are valid bounded rewards. -/
theorem layer_bounded (hm : 0 < m) (ht : t ∈ Set.Icc 0 ((Real.sqrt m)⁻¹ ^ H))
    (h : ℕ) (z : Layer m × Bool) : layerMean H t h z ∈ Set.Icc (0:ℝ) 1 := by
  have a := amplitude_bounds hm ht h
  have b := amplitude_bounds hm ht (h+1)
  have hs := Real.one_le_sqrt.mpr (by exact_mod_cast hm : (1:ℝ) ≤ m)
  rcases z with ⟨(_ | i),u⟩
  · simp only [layerMean]
    split
    · have e := amplitude_step m H t (h := h) (by omega)
      exact ⟨by nlinarith [b.1],by linarith [b.1,a.2]⟩
    · simpa only [sub_zero] using a
  · simp only [layerMean]
    split
    · simp
    · simpa [amplitude] using amplitude_bounds hm ht H

/-- The disjoint union of the two finite discrete parts has measurable points. -/
theorem layer_singletons (m : ℕ) : MeasurableSingletonClass (Layer m) :=
  ⟨fun _ => measurableSet_sum_iff.mpr
    ⟨(Set.toFinite _).measurableSet,(Set.toFinite _).measurableSet⟩⟩

/-- A model with the specified transitions and mean rewards exists for the entire parameter range. -/
theorem layer_exists :
  ∀ (m H : ℕ) (t : ℝ), 0 < m → 0 < H → t ∈ Set.Icc 0 ((Real.sqrt m)⁻¹ ^ H) →
    ∃ M : Model (Layer m) Bool, layerSpec H t M := by
  intro m H t hm _ ht
  letI := layer_singletons m
  let M : Model (Layer m) Bool :=
    { P := fun _ => Kernel.deterministic layerStep (measurable_of_finite _)
      prob := fun _ => inferInstance
      r := layerMean H t
      meas := fun _ => measurable_of_finite _
      bounds := layer_bounded hm ht }
  exact ⟨M,fun _ _ z => ⟨rfl,Kernel.deterministic_apply (measurable_of_finite _) z⟩⟩
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Lift a sequence of stochastic state kernels to the history interface in remaining-step order. -/
theorem state_lift (K : ℕ → Kernel S A) (hk : ∀ k, IsMarkovKernel (K k)) :
    ∃ π : Rule S A, stateOnly π ∧ ∀ k p s, π.law k (p,s) = K k s := by
  let π : Rule S A := {
    law := fun k => (K k).comap Prod.snd measurable_snd
    markov := fun k => by letI := hk k;infer_instance }
  exact ⟨π,fun _ _ _ _ => rfl,fun _ _ _ => rfl⟩

/-- The same state rule after every prefix gives the same forced return after every prefix. -/
theorem forced_state (M : Model S A) (π : Rule S A) (hπ : stateOnly π) (k : ℕ)
    (p q : Past S A) (z : S × A) :
    runQ M π k p z = runQ M π k q z := by
  induction k generalizing p q z with
  | zero => simp [runQ]
  | succ k ih =>
    rw [runQ,runQ]
    have he (s : S) :
        (∫ a, runQ M π k (push p z) (s,a) ∂π.law (k-1) (push p z,s)) =
        ∫ a, runQ M π k (push q z) (s,a) ∂π.law (k-1) (push q z,s) := by
      simp only [hπ (k-1) (push p z) (push q z) s, ih (push p z) (push q z)]
    simp only [he]
end

section
variable {m H : ℕ} {t : ℝ} {M : Model (Layer m) Bool}
    (hs : layerSpec H t M) (π : Rule (Layer m) Bool)
include hs

/-- The calendar Bellman step evaluates the continuation at one deterministic successor. -/
theorem layer_return {h : ℕ} (hh : h < H) (p : Past (Layer m) Bool)
    (z : Layer m × Bool) :
    runQ (reverseData M H) π (H-h) p z = layerMean H t h z +
      runV (reverseData M H) π (H-(h+1)) (push p z) (layerStep z) := by
  letI := layer_singletons m
  rw [show H-h = H-(h+1)+1 by omega,runQ_step]
  simp only [reverseData,show H-1-(H-(h+1)) = h by omega,(hs h hh z).1,(hs h hh z).2,
    integral_dirac]

/-- The special state has known value for every policy, even one using its history. -/
theorem special_value (h : ℕ) (hh : h ≤ H) (p : Past (Layer m) Bool) :
    runV (reverseData M H) π (H-h) p (Sum.inl ()) =
      if h < H then amplitude m H t h else 0 := by
  induction hh using Nat.decreasingInduction generalizing p with
  | self => simp [runV,runQ]
  | of_succ h hh ih =>
    have ht : h < H := by omega
    have he (a : Bool) : runQ (reverseData M H) π (H-h) p (Sum.inl (),a) =
        amplitude m H t h := by
      rw [layer_return hs π ht]
      simp only [layerStep,ite_self,ih,layerMean,sub_add_cancel]
    simp only [runV,he,if_pos ht,integral_const,probReal_univ,one_smul]

/-- Jumping from an ordinary state yields the next amplitude, including the terminal mean. -/
theorem jump_value {h : ℕ} (hh : h < H) (p : Past (Layer m) Bool) (i : Fin m) :
    runQ (reverseData M H) π (H-h) p (Sum.inr i,true) = amplitude m H t (h+1) := by
  rw [layer_return hs π hh]
  simp only [layerStep,if_true,special_value hs π (h+1) hh,layerMean]
  by_cases hi : h+1 < H
  · simp [hi]
  · simp [hi,amplitude,show H-(h+1) = 0 by omega]

/-- At the special state both first actions have exactly the same value. -/
theorem special_action {h : ℕ} (hh : h < H) (p : Past (Layer m) Bool) (a : Bool) :
    runQ (reverseData M H) π (H-h) p (Sum.inl (),a) = amplitude m H t h := by
  rw [layer_return hs π hh]
  simp only [layerStep,ite_self,special_value hs π (h+1) hh,layerMean,sub_add_cancel]
end

section
variable {m H : ℕ} {t : ℝ} {M : Model (Layer m) Bool}

/-- The coordinates are ordinary-state action values at a common fixed prefix. -/
theorem layer_linear (hm : 0 < m) (hs : layerSpec H t M) : policySpan M H layerFeature := by
  intro π hπ h hh
  let q : Past (Layer m) Bool := fun _ => Sum.inl ()
  let w := fun i : Bool × Fin m => runQ (reverseData M H) π (H-h) q (observedInput i)
  refine ⟨w,?_⟩
  rintro p ⟨(_ | i),a⟩
  · rw [special_action hs π hh,special_dot]
    have he (j : Fin m) : w (true,j) = amplitude m H t (h+1) := jump_value hs π hh q j
    simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [amplitude_step m H t hh]
    have hu := Real.sq_sqrt (show (0:ℝ) ≤ m by positivity)
    have hp : 0 < Real.sqrt m := by positivity
    field_simp
    nlinarith [congrArg (fun x => x * amplitude m H t (h+1)) hu]
  · rw [forced_state _ π hπ _ p q]
    change w (a,i) = w ⬝ᵥ layerFeature (observedInput (a,i))
    simp [dotProduct,observed_basis]

/-- All Markov policies are realizable. Even history-dependent policies agree at the special start. -/
theorem layer_span :
  ∀ (m H : ℕ) (t : ℝ) (M : Model (Layer m) Bool), 0 < m → 0 < H →
    t ∈ Set.Icc 0 ((Real.sqrt m)⁻¹ ^ H) → layerSpec H t M →
    policySpan M H layerFeature ∧
    ∀ π : Rule (Layer m) Bool, ∀ p,
      runV (reverseData M H) π H p (Sum.inl ()) = t * Real.sqrt m ^ H := by
  intro m H t M hm hH _ hs
  refine ⟨layer_linear hm hs,fun π p => ?_⟩
  simpa [hH,amplitude] using special_value hs π 0 (by omega) p
end

end BanditRLProof.FixedRegression

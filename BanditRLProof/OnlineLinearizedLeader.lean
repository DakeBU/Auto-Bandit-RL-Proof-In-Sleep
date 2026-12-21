import BanditRLProof.OnlineProximalLeader
/-!
Orabona v10, Algorithm 7.2 and the following comparison (printed p. 105).
The same feedback determines the trajectory and the two regret inequalities.
Positive rates allow a signed correction. The shorter bound holds when rates
are nonincreasing. The conditional chain uses any finite-dimensional norm.
-/

open Set Finset BanditRL.OnlineKTRate BanditRL.OnlineConvex BanditRL.OnlineSubgradientDescent
noncomputable section
namespace BanditRL.OnlineLearning.Leader

/-- Minimize against strictly earlier functionals, then select a global support of the actual loss. -/
def linearized {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (φ : ℕ → E → ℝ) (ℓ : ℕ → E → EReal)
    (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ) (T : ℕ) : Prop :=
  play V.carrier φ (linear g) x T ∧
    ∀ i < T, SubdifferentiableOn V (ℓ i) ∧ vec (g i) ∈ SourceSubdifferential (ℓ i) (x i)

section
/-- The minimizing set depends on the current penalty on the carrier and strictly earlier feedback. -/
theorem linear_past :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Set E) (φ χ : ℕ → E → ℝ) (g h : ℕ → E →L[ℝ] ℝ) (i : ℕ),
    (∀ z ∈ V, φ i z = χ i z) → (∀ j < i, g j = h j) →
    choices V φ (linear g) i = choices V χ (linear h) i := by
  intro E _ _ _ V φ χ g h i hφ hg
  have he (z) (hz : z ∈ V) : obj φ (linear g) i z = obj χ (linear h) i z := by
    unfold obj
    rw [hφ z hz]
    congr 1
    refine sum_congr rfl (fun j hj => ?_)
    simp only [linear,hg j (mem_range.mp hj)]
  ext z
  constructor
  · intro hz
    refine ⟨hz.1,fun u hu => ?_⟩
    rw [← he z hz.1,← he u hu]
    exact hz.2 u hu
  · intro hz
    refine ⟨hz.1,fun u hu => ?_⟩
    rw [he z hz.1,he u hu]
    exact hz.2 u hu

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A selected vector is recovered after converting it to a functional. -/
theorem selected_vec (f : E → EReal) (x : E) :
    vec (InnerProductSpace.toDual ℝ E (currentSubgradient f x)) = currentSubgradient f x := by
  simp [vec]
end

section
/-- Append an admissible decision, then choose a support at that very decision. -/
theorem linear_extend {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (φ : ℕ → E → ℝ) (ℓ : ℕ → E → EReal)
    (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ) (i : ℕ) (z : E)
    (h : linearized V φ ℓ x g i) (hc : ∀ j < i, vec (g j) = currentSubgradient (ℓ j) (x j))
    (hz : z ∈ choices V.carrier φ (linear g) i) (hl : SubdifferentiableOn V (ℓ i)) :
    ∃ y k, linearized V φ ℓ y k (i+1) ∧
      ∀ j < i+1, vec (k j) = currentSubgradient (ℓ j) (y j) := by
  let y := Function.update x i z
  let k := Function.update g i (InnerProductSpace.toDual ℝ E (currentSubgradient (ℓ i) z))
  have hy (j) (hj : j < i) : y j = x j := Function.update_of_ne hj.ne _ _
  have hk (j) (hj : j < i) : k j = g j := Function.update_of_ne hj.ne _ _
  have hyi : y i = z := Function.update_self _ _ _
  have hki : vec (k i) = currentSubgradient (ℓ i) z := by
    unfold k
    rw [Function.update_self,selected_vec]
  refine ⟨y,k,⟨?_,?_⟩,?_⟩
  · intro j hj
    rw [linear_past V.carrier φ φ k g j (fun _ _ => rfl)
      (fun a ha => hk a (by omega))]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with he|he
    · rw [he,hyi]
      exact hz
    · rw [hy j he]
      exact h.1 j he
  · intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with he|he
    · rw [he,hyi,hki]
      exact ⟨hl,currentSubgradient_mem V _ hl z hz.1⟩
    · rw [hy j he,hk j he]
      exact h.2 j he
  · intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with he|he
    · rw [he,hyi,hki]
    · rw [hy j he,hk j he]
      exact hc j he

/-- Scaled closed strongly convex penalties permit a full legal trajectory, even at zero horizon. -/
theorem linear_run :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (ψ : E → ℝ) (μ : ℝ) (ℓ : ℕ → E → EReal)
    (T : ℕ) (η : ℕ → ℝ) (m : ℝ),
    penaltyLaw V.carrier ψ μ → (∀ i < T, 0 < η i) →
    (∀ i < T, SubdifferentiableOn V (ℓ i)) →
    ∃ x g, linearized V (scaledPenalty ψ m η T) ℓ x g T ∧
      ∀ i < T, vec (g i) = currentSubgradient (ℓ i) (x i) := by
  intro E _ _ _ V ψ μ ℓ T η m h hη hl
  let φ := scaledPenalty ψ m η T
  suffices ∀ i ≤ T, ∃ x g, linearized V φ ℓ x g i ∧
      ∀ j < i, vec (g j) = currentSubgradient (ℓ j) (x j) from this T le_rfl
  intro i hi
  induction i with
  | zero =>
    exact ⟨0,0,⟨fun j hj => by omega,fun j hj => by omega⟩,fun j hj => by omega⟩
  | succ i ih =>
    obtain ⟨x,g,hx,hg⟩ := ih (by omega)
    obtain ⟨z,hz,_⟩ := (choices_available V.carrier ψ μ (linear g) T η m h
      (linear_supported g _ _) (by omega) hη).2 i (by omega)
    exact linear_extend V φ ℓ x g i z hx hg hz (hl i hi)
end

section
/-- Only supports at the played points, tested against feasible comparators, are needed. -/
theorem relative_transfer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Set E) (ℓ : ℕ → E → ℝ) (x : ℕ → E)
    (g : ℕ → E →L[ℝ] ℝ) (T : ℕ) (u : E) (hu : u ∈ V)
    (hg : ∀ i < T, ∀ z ∈ V, ℓ i (x i) + g i (z-x i) ≤ ℓ i z) :
    comparatorRegret ℓ x u T ≤ comparatorRegret (fun i z => g i z) x u T := by
  rw [comparatorRegret_eq_sum,comparatorRegret_eq_sum]
  apply sum_le_sum
  intro i hi
  have h := hg i (mem_range.mp hi) u hu
  rw [map_sub] at h
  linarith

/-- With nonincreasing rates every next penalty gap has a nonpositive coefficient. -/
theorem corrections_nonpos {E : Type*} (V : Set E) (ψ : E → ℝ) (η : ℕ → ℝ) (x : ℕ → E)
    (p : E) (T : ℕ) (hp : IsMinOn ψ V p) (hx : ∀ i < T, x i ∈ V)
    (hη : ∀ i < T, 0 < η i) (hdec : ∀ i, i+1 < T → η (i+1) ≤ η i) :
    ∑ i ∈ range (T-1), (1 / η i - 1 / η (i+1)) * (ψ (x (i+1)) - ψ p) ≤ 0 := by
  apply sum_nonpos
  intro i hi
  have hi' := mem_range.mp hi
  have hj : i+1 < T := by omega
  exact mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (one_div_le_one_div_of_le (hη _ hj) (hdec i hj)))
    (sub_nonneg.mpr (hp (hx _ hj)))

/-- The dual norm and the feedback used for the linearized plays refer to the same functionals. -/
theorem dual_chain :
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Set E) (ψ : E → ℝ) (μ : ℝ) (ℓ : ℕ → E → ℝ)
    (T : ℕ) (η : ℕ → ℝ) (p : E) (x : ℕ → E) (u : E) (g : ℕ → E →L[ℝ] ℝ),
    penaltyLaw V ψ μ → 0 < T → (∀ i < T, 0 < η i) →
    p ∈ V → IsMinOn ψ V p →
    play V (scaledPenalty ψ (ψ p) η T) (fun i z => (g i z : EReal)) x T → u ∈ V →
    (∀ i < T, ∀ z ∈ V, ℓ i (x i) + g i (z-x i) ≤ ℓ i z) →
    let L := comparatorRegret (fun i z => g i z) x u T
    let B := (ψ u - ψ p) / η (T-1) + ∑ i ∈ range T, η i / (2*μ) * ‖g i‖^2
    comparatorRegret ℓ x u T ≤ L ∧
    L ≤ B + (∑ i ∈ range (T-1), (1 / η i - 1 / η (i+1)) * (ψ (x (i+1)) - ψ p)) ∧
    ((∀ i, i+1 < T → η (i+1) ≤ η i) → L ≤ B) := by
  intro E _ _ _ V ψ μ ℓ T η p x u g h hT hη hpm hp hx hu hg L B
  let f := fun (i : ℕ) (z : E) => (g i z : EReal)
  have hs (i : ℕ) (y z : E) :
      (f i y).toReal + g i (z-y) ≤ (f i z).toReal := by
    simp only [f,EReal.toReal_coe,map_sub]
    linarith
  have hf : supportedLosses V f T := by
    intro i _ y _
    exact ⟨by simp only [f,EReal.toReal_coe],g i,fun z _ => hs i y z⟩
  have bound := variable_regret V ψ μ f T η p x u g h hf hT hη hpm hp hx hu
    (fun i _ z _ => hs i _ z)
  simp only [f,EReal.toReal_coe] at bound
  refine ⟨relative_transfer V ℓ x g T u hu hg,bound,fun hd => ?_⟩
  exact bound.trans (add_le_of_nonpos_right
    (corrections_nonpos V ψ η x p T hp (fun i hi => (hx i hi).1) hη hd))
end

section
/-- Evaluate the ambient support inequality only after proving finiteness on the carrier. -/
theorem linear_support {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Domain (E := E)} {φ : ℕ → E → ℝ} {ℓ : ℕ → E → EReal}
    {x : ℕ → E} {g : ℕ → E →L[ℝ] ℝ} {T : ℕ}
    (h : linearized V φ ℓ x g T) (i : ℕ) (hi : i < T) (z : E) (hz : z ∈ V.carrier) :
    (ℓ i (x i)).toReal + g i (z-x i) ≤ (ℓ i z).toReal := by
  obtain ⟨hl,hg⟩ := h.2 i hi
  have hb := hg z
  rw [finite_loss V _ hl (x i) (h.1 i hi).1,finite_loss V _ hl z hz,
    ← EReal.coe_add,EReal.coe_le_coe_iff] at hb
  simpa only [vec,InnerProductSpace.toDual_symm_apply] using hb

/-- The linear regret uses the support selected in this trajectory. -/
theorem linear_transfer :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (φ : ℕ → E → ℝ) (ℓ : ℕ → E → EReal)
    (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ) (T : ℕ) (u : E),
    linearized V φ ℓ x g T → u ∈ V.carrier →
    comparatorRegret (fun i z => (ℓ i z).toReal) x u T ≤
      comparatorRegret (fun i z => g i z) x u T := by
  intro E _ _ _ V φ ℓ x g T u h hu
  exact relative_transfer V.carrier _ x g T u hu (linear_support h)

/-- The shorter regret estimate holds when the rates are nonincreasing. -/
theorem linear_cost :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (ψ : E → ℝ) (μ : ℝ) (ℓ : ℕ → E → EReal)
    (T : ℕ) (η : ℕ → ℝ) (p : E) (x : ℕ → E) (u : E) (g : ℕ → E →L[ℝ] ℝ),
    penaltyLaw V.carrier ψ μ → 0 < T → (∀ i < T, 0 < η i) →
    p ∈ V.carrier → IsMinOn ψ V.carrier p →
    linearized V (scaledPenalty ψ (ψ p) η T) ℓ x g T → u ∈ V.carrier →
    let R := comparatorRegret (fun i z => (ℓ i z).toReal) x u T
    let B := (ψ u - ψ p) / η (T-1) + ∑ i ∈ range T, η i / (2*μ) * ‖g i‖^2
    R ≤ B + (∑ i ∈ range (T-1), (1 / η i - 1 / η (i+1)) * (ψ (x (i+1)) - ψ p)) ∧
    ((∀ i, i+1 < T → η (i+1) ≤ η i) → R ≤ B) := by
  intro E _ _ _ V ψ μ ℓ T η p x u g h hT hη hpm hp hx hu R B
  obtain ⟨hr,hb,hd⟩ := dual_chain V.carrier ψ μ (fun i z => (ℓ i z).toReal)
    T η p x u g h hT hη hpm hp hx.1 hu (linear_support hx)
  exact ⟨hr.trans hb,fun hdec => hr.trans (hd hdec)⟩
end

end BanditRL.OnlineLearning.Leader

import BanditRLProof.OnlineLinearizedLeader
import BanditRLProof.OnlineFenchel
import BanditRLProof.OnlineBregmanProximal
/-!
Orabona v10, Lemma 7.10, Equation (7.2) and Remark 7.11 (printed pp. 105 and 106).
Every dual value in the leader identity is finite. The singleton example
refutes the subsequent displayed divergence identity. The discrepancy and
the corrected formula are derived separately.
-/

open Set Finset BanditRL.OnlineKTRate BanditRL.OnlineConvex BanditRL.OnlineBregman
noncomputable section
namespace BanditRL.OnlineLearning.Leader

/-- Negative sum of the strictly earlier feedback vectors. -/
def dualState {E : Type*} [NormedAddCommGroup E] (g : ℕ → E) (i : ℕ) : E :=
  -(∑ j ∈ range i, g j)

/-- Extend the penalty by adding the extended-real indicator of the feasible set. -/
def restrictedPenalty {E : Type*} (V : Set E) (ψ : E → ℝ) (z : E) : EReal :=
  (ψ z : EReal) + extendedIndicator V z

/-- Conjugate of the constrained penalty at the current dual state. -/
def dualValue {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Set E) (ψ : ℕ → E → ℝ) (g : ℕ → E) (i : ℕ) : EReal :=
  fenchelConjugate (restrictedPenalty V (ψ i)) (dualState g i)

/-- Fenchel gap of a function at the given primal point and dual vector. -/
def generalGap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (u θ : E) : EReal :=
  f u + fenchelConjugate f θ - (inner ℝ θ u : EReal)

section
/-- The domain constraint contributes zero at feasible points. -/
theorem restricted_eq {E : Type*} (V : Set E) (ψ : E → ℝ) {z : E} (hz : z ∈ V) :
    restrictedPenalty V ψ z = (ψ z : EReal) := by
  simp [restrictedPenalty,extendedIndicator,hz]

/-- A finite leader objective, written directly in real arithmetic. -/
theorem linear_objective {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : ℕ → E → ℝ) (g : ℕ → E) (i : ℕ) (z : E) :
    obj ψ (fun j y => (inner ℝ (g j) y : EReal)) i z =
      ((ψ i z + ∑ j ∈ range i, inner ℝ (g j) z : ℝ) : EReal) := by
  unfold obj
  rw [EReal.coe_add,sum_cast]

/-- A feasible minimizer realizes the dual supremum with a finite value. -/
theorem dual_value :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Set E) (ψ : ℕ → E → ℝ) (g : ℕ → E) (i : ℕ) (z : E),
    z ∈ choices V ψ (fun j y => (inner ℝ (g j) y : EReal)) i →
    dualValue V ψ g i = ((-(ψ i z + ∑ j ∈ range i, inner ℝ (g j) z) : ℝ) : EReal) := by
  intro E _ _ V ψ g i z hz
  unfold dualValue fenchelConjugate
  have he (y) (hy : y ∈ V) :
      (inner ℝ (dualState g i) y : EReal) - restrictedPenalty V (ψ i) y =
        ((-(ψ i y + ∑ j ∈ range i, inner ℝ (g j) y) : ℝ) : EReal) := by
    rw [restricted_eq _ _ hy,← EReal.coe_sub,dualState,inner_neg_left,sum_inner]
    congr 1
    ring
  apply le_antisymm
  · apply iSup_le
    intro y
    by_cases hy : y ∈ V
    · rw [he y hy,EReal.coe_le_coe_iff,neg_le_neg_iff]
      have hh := hz.2 y hy
      rw [linear_objective,linear_objective,EReal.coe_le_coe_iff] at hh
      exact hh
    · simp [restrictedPenalty,extendedIndicator,hy]
  · exact (he z hz.1).symm.le.trans (le_iSup
      (fun y => (inner ℝ (dualState g i) y : EReal) - restrictedPenalty V (ψ i) y) z)
end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : Set E} {ψ : ℕ → E → ℝ} {g x : ℕ → E} {T : ℕ}

/-- Every potential used in the sum is a real value, including the auxiliary endpoint. -/
theorem dual_real (hx : play V ψ (fun j y => (inner ℝ (g j) y : EReal)) x (T+1))
    (i : ℕ) (hi : i ≤ T) :
    (dualValue V ψ g i).toReal = -(ψ i (x i) + ∑ j ∈ range i, inner ℝ (g j) (x i)) ∧
    ((dualValue V ψ g i).toReal : EReal) = dualValue V ψ g i := by
  rw [dual_value V ψ g i (x i) (hx i (by omega)),EReal.toReal_coe]
  exact ⟨rfl,rfl⟩

/-- At the terminal minimizer the signed residual is nonpositive. -/
theorem dual_residual (hx : play V ψ (fun j y => (inner ℝ (g j) y : EReal)) x (T+1))
    (u : E) (hu : u ∈ V) :
    -(dualValue V ψ g T).toReal - ψ T u - inner ℝ (∑ i ∈ range T, g i) u ≤ 0 := by
  have h := (hx T (by omega)).2 u hu
  rw [linear_objective,linear_objective,EReal.coe_le_coe_iff] at h
  rw [(dual_real hx T le_rfl).1,sum_inner]
  linarith

/-- The potential increments telescope while the final penalty leaves the prefix unchanged. -/
theorem dual_identity :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Set E) (ψ : ℕ → E → ℝ) (g x : ℕ → E) (T : ℕ) (u : E),
    play V ψ (fun j y => (inner ℝ (g j) y : EReal)) x (T+1) → u ∈ V →
    let P := fun i => (dualValue V ψ g i).toReal
    let D := -P T - ψ T u - inner ℝ (∑ i ∈ range T, g i) u
    (∑ i ∈ range T, inner ℝ (g i) (x i-u)) =
      ψ T u + P 0 + (∑ i ∈ range T, (P (i+1) - P i + inner ℝ (g i) (x i))) + D ∧
    D ≤ 0 ∧
    ∀ φ : ℕ → E → ℝ, (∀ i < T, ψ i = φ i) →
      ∀ y, play V ψ (fun j z => (inner ℝ (g j) z : EReal)) y T ↔
        play V φ (fun j z => (inner ℝ (g j) z : EReal)) y T := by
  intro E _ _ V ψ g x T u hx hu P D
  refine ⟨?_,dual_residual hx u hu,fun φ => (decisions V ψ φ (fun j z => (inner ℝ (g j) z : EReal)) T ⟨u,hu⟩).2.1⟩
  unfold D
  simp only [inner_sub_right,sum_add_distrib,sum_inner]
  rw [sum_range_sub P,sum_sub_distrib]
  ring
end

section
/-- Properness rules out a negative infinite conjugate even off the domain. -/
theorem gap_nonneg :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (u θ : E), SourceProper f → 0 ≤ generalGap f u θ := by
  intro E _ _ f u θ hf
  unfold generalGap
  apply (EReal.sub_nonneg (Or.inr (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_bot _))).mpr
  have lower (z : E) : (inner ℝ θ z : EReal) - f z ≤ fenchelConjugate f θ :=
    le_iSup (fun y => (inner ℝ θ y : EReal) - f y) z
  by_cases ht : f u = ⊤
  · obtain ⟨z,r,hr⟩ := hf.2
    have h := lower z
    rw [hr,← EReal.coe_sub] at h
    rw [ht,EReal.top_add_of_ne_bot (ne_of_gt ((EReal.bot_lt_coe _).trans_le h))]
    exact le_top
  · have hu := EReal.coe_toReal ht (hf.1 u)
    have h := lower u
    rw [← hu] at h ⊢
    exact (EReal.sub_add_cancel (a := (inner ℝ θ u : EReal)) (b := (f u).toReal)).symm.le.trans
      ((add_le_add_left h _).trans_eq (add_comm _ _))

/-- At a differentiable convex base, the conjugate is attained at that base. -/
theorem smooth_gap :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ψ : E → ℝ) (u y : E), ConvexOn ℝ univ ψ → DifferentiableAt ℝ ψ y →
    generalGap (fun z => (ψ z : EReal)) u (gradient ψ y) = (divergence ψ u y : EReal) := by
  intro E _ _ _ ψ u y hc hd
  have he : fenchelConjugate (fun z => (ψ z : EReal)) (gradient ψ y) =
      ((inner ℝ (gradient ψ y) y - ψ y : ℝ) : EReal) := by
    apply le_antisymm
    · apply iSup_le
      intro z
      have h := divergence_nonneg univ ψ hc z y (mem_univ _) (mem_univ _) hd
      rw [divergence_eq_gradient _ _ _ hd,inner_sub_right] at h
      rw [← EReal.coe_sub,EReal.coe_le_coe_iff]
      linarith
    · rw [EReal.coe_sub]
      exact le_iSup (fun z => (inner ℝ (gradient ψ y) z : EReal) - (ψ z : EReal)) y
  unfold generalGap
  rw [he,← EReal.coe_add,← EReal.coe_sub,divergence_eq_gradient _ _ _ hd,inner_sub_right]
  congr 1
  ring
end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A bounded-below penalty need not attain its infimum for the zero-state formula. -/
theorem zero_value (V : Set E) (ψ : E → ℝ) (hn : V.Nonempty) (hb : BddBelow (ψ '' V)) :
    fenchelConjugate (restrictedPenalty V ψ) 0 = ((-sInf (ψ '' V) : ℝ) : EReal) := by
  let P := fenchelConjugate (restrictedPenalty V ψ) 0
  have high : P ≤ ((-sInf (ψ '' V) : ℝ) : EReal) := by
    apply iSup_le
    intro z
    by_cases hz : z ∈ V
    · rw [restricted_eq _ _ hz,← EReal.coe_sub,EReal.coe_le_coe_iff,inner_zero_left,zero_sub]
      exact neg_le_neg (csInf_le hb ⟨z,hz,rfl⟩)
    · simp [restrictedPenalty,extendedIndicator,hz]
  have low (z) (hz : z ∈ V) : ((-ψ z : ℝ) : EReal) ≤ P := by
    have he := le_iSup (fun y => (inner ℝ (0:E) y : EReal) - restrictedPenalty V ψ y) z
    rw [restricted_eq _ _ hz,← EReal.coe_sub,inner_zero_left,zero_sub] at he
    exact he
  obtain ⟨z,hz⟩ := hn
  have hP : (P.toReal : EReal) = P := EReal.coe_toReal
    (ne_of_lt (high.trans_lt (EReal.coe_lt_top _)))
    (ne_of_gt ((EReal.bot_lt_coe _).trans_le (low z hz)))
  apply le_antisymm high
  rw [← hP,EReal.coe_le_coe_iff,neg_le]
  refine le_csInf (show (ψ '' V).Nonempty from ⟨ψ z,z,hz,rfl⟩) ?_
  rintro _ ⟨y,hy,rfl⟩
  have h := low y hy
  rw [← hP,EReal.coe_le_coe_iff] at h
  exact neg_le.mp h

/-- The initial gap needs only a finite infimum and a feasible comparator. -/
theorem zero_gap (V : Set E) (ψ : E → ℝ) (u : E) (hu : u ∈ V)
    (hb : BddBelow (ψ '' V)) :
    generalGap (restrictedPenalty V ψ) u 0 = ((ψ u - sInf (ψ '' V) : ℝ) : EReal) := by
  unfold generalGap
  rw [restricted_eq _ _ hu,zero_value V ψ ⟨u,hu⟩ hb,inner_zero_left,EReal.coe_zero,
    sub_zero,← EReal.coe_add,sub_eq_add_neg]
end

section
/-- A singleton forces the supporting gap to vanish at its only feasible point. -/
theorem singleton_gap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E → ℝ) (u θ : E) : generalGap (restrictedPenalty {u} ψ) u θ = 0 := by
  have h : fenchelConjugate (restrictedPenalty {u} ψ) θ =
      ((inner ℝ θ u - ψ u : ℝ) : EReal) := by
    apply le_antisymm
    · apply iSup_le
      intro z
      by_cases hz : z = u
      · subst z
        rw [restricted_eq _ _ (mem_singleton u),EReal.coe_sub]
      · simp [restrictedPenalty,extendedIndicator,hz]
    · have h := le_iSup (fun z => (inner ℝ θ z : EReal) - restrictedPenalty {u} ψ z) u
      rw [restricted_eq _ _ (mem_singleton u),← EReal.coe_sub] at h
      exact h
  unfold generalGap
  rw [restricted_eq _ _ (mem_singleton u),h,← EReal.coe_add,← EReal.coe_sub]
  convert EReal.coe_zero using 2
  ring

/-- One round at a nonzero singleton refutes the displayed gap rewrite in Remark 7.11. -/
theorem singleton_failure :
  let V : Set ℝ := {1}
  let ψ := fun (_ : ℕ) (_ : ℝ) => (0:ℝ)
  let g := fun _ : ℕ => (1:ℝ)
  let x := fun _ : ℕ => (1:ℝ)
  let u := (1:ℝ)
  let B := fun i θ => (generalGap (restrictedPenalty V (ψ i)) u θ).toReal
  play V ψ (fun j z => (inner ℝ (g j) z : EReal)) x (1+1) ∧
    u ∈ V ∧ (⨅ z : V, ψ 0 z) = (⨅ z : V, ψ 1 z) ∧
    (∑ i ∈ range 1, inner ℝ (g i) (x i-u)) = 0 ∧
    B 1 0 + (∑ i ∈ range 1,
      (B (i+1) (dualState g (i+1)) - B i (dualState g i) + inner ℝ (g i) (x i))) -
      B 1 (dualState g 1) = 1 := by
  intro V ψ g x u B
  refine ⟨?_,mem_singleton _,rfl,?_,?_⟩
  · intro i _
    refine ⟨mem_singleton _,?_⟩
    intro z hz
    have h : z = 1 := hz
    subst z
    exact le_rfl
  · simp [x,u]
  · have he (i θ) : B i θ = 0 := by
      unfold B
      change (generalGap (restrictedPenalty {u} (ψ i)) u θ).toReal = 0
      rw [singleton_gap,EReal.toReal_zero]
    simp [he,g,x]
end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : Set E} {ψ : ℕ → E → ℝ} {g x : ℕ → E} {T : ℕ}

/-- A played prefix makes the corresponding generalized divergence finite. -/
theorem played_gap (hx : play V ψ (fun j y => (inner ℝ (g j) y : EReal)) x (T+1))
    (u : E) (hu : u ∈ V) (i : ℕ) (hi : i ≤ T) :
    generalGap (restrictedPenalty V (ψ i)) u (dualState g i) =
      ((ψ i u + (dualValue V ψ g i).toReal + ∑ j ∈ range i, inner ℝ (g j) u : ℝ) : EReal) := by
  unfold generalGap
  rw [restricted_eq _ _ hu,EReal.coe_add,EReal.coe_add,(dual_real hx i hi).2]
  unfold dualValue dualState
  rw [inner_neg_left,sum_inner,EReal.coe_neg,sub_eq_add_neg,neg_neg]

/-- The initial minimizer supplies the missing lower bound for the first penalty. -/
theorem initial_minimum (hx : play V ψ (fun j y => (inner ℝ (g j) y : EReal)) x (T+1)) :
    IsLeast (ψ 0 '' V) (ψ 0 (x 0)) := by
  have h := hx 0 (Nat.zero_lt_succ T)
  refine ⟨⟨x 0,h.1,rfl⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have he := h.2 z hz
  simpa only [linear_objective,range_zero,sum_empty,add_zero,EReal.coe_le_coe_iff] using he

/-- Equal endpoint infima identify the difference of zero-state gaps with the penalty change. -/
theorem endpoint_change (hx : play V ψ (fun j y => (inner ℝ (g j) y : EReal)) x (T+1))
    (u : E) (hu : u ∈ V) (he : sInf (ψ 0 '' V) = sInf (ψ T '' V))
    (hb : BddBelow (ψ T '' V)) :
    (generalGap (restrictedPenalty V (ψ T)) u 0).toReal -
      (generalGap (restrictedPenalty V (ψ 0)) u (dualState g 0)).toReal =
      ψ T u - ψ 0 u := by
  have hz : dualState g 0 = 0 := by simp [dualState]
  rw [hz,zero_gap _ _ _ hu hb,zero_gap _ _ _ hu (initial_minimum hx).bddBelow,
    EReal.toReal_coe,EReal.toReal_coe,he]
  ring
end

section
/-- The displayed expression in Remark 7.11 differs from regret by two comparator terms. -/
theorem gap_discrepancy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Set E) (ψ : ℕ → E → ℝ) (g x : ℕ → E) (T : ℕ) (u : E)
    (hx : play V ψ (fun j y => (inner ℝ (g j) y : EReal)) x (T+1)) (hu : u ∈ V)
    (he : sInf (ψ 0 '' V) = sInf (ψ T '' V)) (hb : BddBelow (ψ T '' V)) :
    let B := fun i θ => (generalGap (restrictedPenalty V (ψ i)) u θ).toReal
    B T 0 + (∑ i ∈ range T,
      (B (i+1) (dualState g (i+1)) - B i (dualState g i) + inner ℝ (g i) (x i))) -
      B T (dualState g T) - (∑ i ∈ range T, inner ℝ (g i) (x i-u)) =
      ψ T u - ψ 0 u + inner ℝ (∑ i ∈ range T, g i) u := by
  intro B
  have hend : B T 0 - B 0 (dualState g 0) = ψ T u - ψ 0 u := endpoint_change hx u hu he hb
  simp only [inner_sub_right,sum_add_distrib,sum_inner]
  rw [sum_range_sub (fun i => B i (dualState g i)),sum_sub_distrib]
  linarith

/-- Subtract the comparator penalty increment and center the linear charge at the comparator. -/
theorem gap_repair :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Set E) (ψ : ℕ → E → ℝ) (g x : ℕ → E) (T : ℕ) (u : E),
    play V ψ (fun j y => (inner ℝ (g j) y : EReal)) x (T+1) → u ∈ V →
    sInf (ψ 0 '' V) = sInf (ψ T '' V) → BddBelow (ψ T '' V) →
    let B := fun i θ => (generalGap (restrictedPenalty V (ψ i)) u θ).toReal
    (∑ i ∈ range T, inner ℝ (g i) (x i-u)) =
      B T 0 + (∑ i ∈ range T, (B (i+1) (dualState g (i+1)) - B i (dualState g i) -
        (ψ (i+1) u - ψ i u) + inner ℝ (g i) (x i-u))) - B T (dualState g T) := by
  intro E _ _ V ψ g x T u hx hu he hb B
  have hend : B T 0 - B 0 (dualState g 0) = ψ T u - ψ 0 u := endpoint_change hx u hu he hb
  rw [sum_add_distrib,sum_sub_distrib,sum_range_sub (fun i => B i (dualState g i)),
    sum_range_sub (fun i => ψ i u)]
  linarith
end

end BanditRL.OnlineLearning.Leader

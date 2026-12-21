import BanditRLProof.OnlineLocalSplit
/-!
Orabona v10, Lemma 7.15 (printed pp. 108-109), corrected scope.
Convex feasible set, given choices and real potentials on the entire space.
Choose both intermediate points before introducing the comparator.
-/

open Set Finset BanditRL.OnlineBregman
noncomputable section
namespace BanditRL.OnlineLearning.Leader

section
theorem line_remainder (f p q : ℝ → ℝ) (hp : ∀ t, HasDerivAt f (p t) t)
    (hq : ∀ t, HasDerivAt p (q t) t) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, f 1 - f 0 - p 0 = q t / 2 := by
  let a := f 1 - f 0 - p 0
  let b (t : ℝ) := f t - p 0 * t - a * t^2
  let c (t : ℝ) := p t - p 0 - (2*a)*t
  have hb (t : ℝ) : HasDerivAt b (c t) t := by
    convert ((hp t).sub ((hasDerivAt_id' t).const_mul (p 0))).sub
      (((hasDerivAt_id' t).pow 2).const_mul a) using 1
    simp [c]
    ring
  have hc (t : ℝ) : HasDerivAt c (q t - 2*a) t := by
    simpa [c] using ((hq t).sub_const (p 0)).sub ((hasDerivAt_id' t).const_mul (2*a))
  have e : b 0 = b 1 := by simp [b,a]
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_zero (f' := c) zero_lt_one
    (fun t _ => (hb t).continuousAt.continuousWithinAt) e (fun t _ => hb t)
  have d : c 0 = c u := by rw [he]; simp [c]
  obtain ⟨t,ht,he'⟩ := exists_hasDerivAt_eq_zero (f' := fun v => q v - 2*a) hu.1
    (fun v _ => (hc v).continuousAt.continuousWithinAt) d (fun v _ => hc v)
  refine ⟨t,⟨ht.1,ht.2.trans hu.2⟩,?_⟩
  change a = q t / 2
  linarith
end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem invert_positive (H : E →L[ℝ] E) (hp : ∀ u, u ≠ 0 → 0 < inner ℝ u (H u)) :
    H.IsInvertible := by
  have hi : Function.Injective H.toLinearMap := by
    intro u v h
    change H u = H v at h
    by_contra he
    have h' := hp (u-v) (sub_ne_zero.mpr he)
    simp [map_sub,h] at h'
  have hb : Function.Bijective H.toLinearMap :=
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨(LinearEquiv.ofBijective H.toLinearMap hb).toContinuousLinearEquiv,rfl⟩

theorem local_square (H : E →L[ℝ] E)
    (hs : ∀ u v, inner ℝ (H u) v = inner ℝ u (H v))
    (hp : ∀ u, u ≠ 0 → 0 < inner ℝ u (H u)) (g d : E) :
    inner ℝ g (-d) - inner ℝ d (H d) / 2 ≤ inner ℝ g (H.inverse g) / 2 := by
  let v := H.inverse g
  have hv : H v = g := (invert_positive H hp).self_apply_inverse _
  have h : 0 ≤ inner ℝ (d+v) (H (d+v)) := by
    by_cases he : d+v = 0
    · simp [he]
    exact (hp _ he).le
  rw [map_add,hv,inner_add_left,inner_add_right,inner_add_right,← hs v d,hv,
    real_inner_comm g d,real_inner_comm g v] at h
  rw [inner_neg_right]
  change -inner ℝ g d - inner ℝ d (H d) / 2 ≤ inner ℝ g v / 2
  linarith
end

section
theorem segment_remainder :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ψ : E → ℝ) (x y : E), curved ψ →
    ∃ z ∈ segment ℝ x y,
      divergence ψ y x = inner ℝ (y-x) (fderiv ℝ (gradient ψ) z (y-x)) / 2 := by
  intro E _ _ _ ψ x y hs
  let d := y - x
  let l (t : ℝ) := x + t • d
  let p (t : ℝ) := inner ℝ (gradient ψ (l t)) d
  let q (t : ℝ) := inner ℝ d (fderiv ℝ (gradient ψ) (l t) d)
  have hl (t : ℝ) : HasDerivAt l d t := by
    simpa [l] using ((hasDerivAt_id' t).smul_const d).const_add x
  have hp (t : ℝ) : HasDerivAt (ψ ∘ l) (p t) t := by
    have h := (hs.1 (l t)).hasFDerivAt.comp_hasDerivAt t (hl t)
    rw [(hs.1 (l t)).hasGradientAt.fderiv_apply] at h
    exact h
  have hq (t : ℝ) : HasDerivAt p (q t) t := by
    have h := (hs.2.1 (l t)).hasFDerivAt.comp_hasDerivAt t (hl t)
    have H := h.inner ℝ (hasDerivAt_const t d)
    rw [inner_zero_right,zero_add,real_inner_comm d] at H
    exact H
  obtain ⟨t,ht,h⟩ := line_remainder _ _ _ hp hq
  refine ⟨l t,⟨1-t,t,sub_nonneg.mpr ht.2.le,ht.1.le,by ring,?_⟩,?_⟩
  · dsimp [l,d]
    module
  · have h0 : l 0 = x := by simp [l]
    have h1 : l 1 = y := by simp [l,d]
    rw [divergence_eq_gradient _ _ _ (hs.1 x)]
    simp only [Function.comp_apply,p,h0,h1] at h
    exact h

theorem local_step :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ψ : E → ℝ) (x y g : E), curved ψ →
    ∃ z ∈ segment ℝ x y, inner ℝ g (x-y) - divergence ψ y x ≤ localCost ψ g z := by
  intro E _ _ _ ψ x y g hs
  obtain ⟨z,hz,h⟩ := segment_remainder ψ x y hs
  refine ⟨z,hz,?_⟩
  rw [h,← neg_sub y x]
  exact local_square _ (hs.2.2 z).1 (hs.2.2 z).2 g (y-x)
end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Set E} {ψ : ℕ → E → ℝ} {g x : ℕ → E} {T : ℕ}

theorem constrained_gain (hv : Convex ℝ V) (i : ℕ) (a b : E) (hb : b ∈ V)
    (ha : a ∈ choices V ψ (fun j z => (inner ℝ (g j) z : EReal)) i)
    (hd : DifferentiableAt ℝ (ψ i) a) :
    (ψ i a + ∑ j ∈ range i, inner ℝ (g j) a) -
      (ψ i b + ∑ j ∈ range i, inner ℝ (g j) b) ≤ -divergence (ψ i) b a := by
  let L := InnerProductSpace.toDual ℝ E (∑ j ∈ range i, g j)
  have hL (u : E) : L u = ∑ j ∈ range i, inner ℝ (g j) u := by
    change inner ℝ (∑ j ∈ range i, g j) u = _
    rw [sum_inner]
  have hm : IsMinOn (fun z => ψ i z + L z) V a := by
    rw [isMinOn_iff]
    intro z hz
    have h := ha.2 z hz
    rwa [linear_objective,linear_objective,EReal.coe_le_coe_iff,← hL,← hL] at h
  have h := hm.localize.hasFDerivWithinAt_nonneg
    (hd.hasFDerivAt.add L.hasFDerivAt).hasFDerivWithinAt
    (sub_mem_posTangentConeAt_of_segment_subset (hv.segment_subset ha.1 hb))
  rw [ContinuousLinearMap.add_apply,map_sub L,hL,hL] at h
  rw [divergence]
  linarith

omit [FiniteDimensional ℝ E] in
theorem mirror_gain (φ : E → ℝ) (a b c v : E) (hc : c ∈ mirrorChoices φ 1 v a) :
    inner ℝ v (a-b) - divergence φ b a ≤ inner ℝ v (a-c) - divergence φ c a := by
  rw [mirrorChoices,Set.mem_setOf_eq,isMinOn_iff] at hc
  have h := hc b (Set.mem_univ _)
  rw [one_smul] at h
  rw [inner_sub_right,inner_sub_right]
  linarith
end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Set E} {ψ : ℕ → E → ℝ} {g x : ℕ → E} {T : ℕ}

omit [FiniteDimensional ℝ E] in
theorem stability_transfer (hx : play V ψ (fun i z => (inner ℝ (g i) z : EReal)) x (T+1))
    (hT : ψ T = ψ (T-1)) (c : ℕ → ℝ)
    (hc : ∀ i < T,
      (ψ i (x i) + ∑ j ∈ range i, inner ℝ (g j) (x i)) -
      (ψ i (x (i+1)) + ∑ j ∈ range i, inner ℝ (g j) (x (i+1))) +
        inner ℝ (g i) (x i - x (i+1)) ≤ c i) (u : E) (hu : u ∈ V) :
    (∑ i ∈ range T, inner ℝ (g i) (x i - u)) ≤
      ψ (T-1) u - sInf (ψ 0 '' V) +
      (∑ i ∈ range (T-1), (ψ i (x (i+1)) - ψ (i+1) (x (i+1)))) +
      ∑ i ∈ range T, c i := by
  let F (i : ℕ) (z : E) := ψ i z + ∑ j ∈ range i, inner ℝ (g j) z
  let r (i : ℕ) := ψ i (x (i+1)) - ψ (i+1) (x (i+1))
  have hr : ∑ i ∈ range T, r i = ∑ i ∈ range (T-1), r i := by
    cases T with
    | zero => rfl
    | succ n =>
      rw [sum_range_succ]
      change ψ (n+1) = ψ n at hT
      simp [r,hT]
  have hs : (∑ i ∈ range T, (F i (x i) - F (i+1) (x (i+1)) + inner ℝ (g i) (x i))) ≤
      (∑ i ∈ range (T-1), r i) + ∑ i ∈ range T, c i := by
    rw [← hr,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have h := hc i (mem_range.mp hi)
    rw [inner_sub_right] at h
    dsimp only [F,r]
    rw [sum_range_succ]
    linarith
  have hmin : F T (x T) ≤ F T u := by
    have h := (hx T (by omega)).2 u hu
    rwa [linear_objective,linear_objective,EReal.coe_le_coe_iff] at h
  have h := real_balance (fun i z => inner ℝ (g i) z) hx x u
  rw [comparatorRegret_eq_sum] at h
  simp only [inner_sub_right]
  rw [h,(initial_minimum hx).csInf_eq]
  change ψ T u - ψ 0 (x 0) + (∑ i ∈ range T,
      (F i (x i) - F (i+1) (x (i+1)) + inner ℝ (g i) (x i))) +
      F T (x T) - F T u ≤ ψ (T-1) u - ψ 0 (x 0) +
      (∑ i ∈ range (T-1), r i) + ∑ i ∈ range T, c i
  rw [hT]
  linarith
end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Set E} {ψ : ℕ → E → ℝ} {g x : ℕ → E} {T : ℕ}

theorem two_segments (hv : Convex ℝ V) (i : ℕ) (a b c : E) (hb : b ∈ V)
    (ha : a ∈ choices V ψ (fun j z => (inner ℝ (g j) z : EReal)) i)
    (hd : curved (ψ i)) (hc : c ∈ mirrorChoices (ψ i) 1 (g i) a) :
    ∃ z w : E, (z ∈ segment ℝ a b ∧ w ∈ segment ℝ a c) ∧
      (ψ i a + ∑ j ∈ range i, inner ℝ (g j) a) -
      (ψ i b + ∑ j ∈ range i, inner ℝ (g j) b) + inner ℝ (g i) (a-b) ≤
        min (localCost (ψ i) (g i) z) (localCost (ψ i) (g i) w) := by
  obtain ⟨z,hz,h₁⟩ := local_step _ a b (g i) hd
  obtain ⟨w,hw,h₂⟩ := local_step _ a c (g i) hd
  have h := constrained_gain (ψ := ψ) (g := g) hv i a b hb ha (hd.1 a)
  refine ⟨z,w,⟨hz,hw⟩,le_trans ?_ (le_min h₁ ((mirror_gain _ a b c _ hc).trans h₂))⟩
  linarith
end

section
theorem local_regret :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Set E) (ψ : ℕ → E → ℝ) (g x y : ℕ → E) (T : ℕ),
    Convex ℝ V → ψ T = ψ (T-1) → (∀ i < T, curved (ψ i)) →
    play V ψ (fun i z => (inner ℝ (g i) z : EReal)) x (T+1) →
    (∀ i < T, y i ∈ mirrorChoices (ψ i) 1 (g i) (x i)) →
    ∃ z w : ℕ → E, (∀ i < T, z i ∈ segment ℝ (x i) (x (i+1)) ∧
      w i ∈ segment ℝ (x i) (y i)) ∧
      ∀ u ∈ V, (∑ i ∈ range T, inner ℝ (g i) (x i - u)) ≤
        ψ (T-1) u - sInf (ψ 0 '' V) +
        (∑ i ∈ range (T-1), (ψ i (x (i+1)) - ψ (i+1) (x (i+1)))) +
        ∑ i ∈ range T, min (localCost (ψ i) (g i) (z i)) (localCost (ψ i) (g i) (w i)) := by
  intro E _ _ _ V ψ g x y T hv hT hd hx hy
  have pair (i : ℕ) (hi : i < T) := two_segments (ψ := ψ) (g := g)
    hv i (x i) (x (i+1)) (y i) (hx (i+1) (by omega)).1
    (hx i (by omega)) (hd i hi) (hy i hi)
  choose! z w h using pair
  refine ⟨z,w,fun i hi => (h i hi).1,?_⟩
  exact stability_transfer (ψ := ψ) (g := g) (x := x) hx hT
    (fun i => min (localCost (ψ i) (g i) (z i)) (localCost (ψ i) (g i) (w i)))
    (fun i hi => (h i hi).2)
end

end BanditRL.OnlineLearning.Leader

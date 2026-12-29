import BanditRLProof.OnlineLearningRegret
import Mathlib
/-!
Orabona v10, pp. 99–100, Algorithm 7.1, Lemma 7.1 and Remarks 7.2–7.4.
Use all minimizers. The identity requires finite minima and rules out an
infinite charge together with an infinite comparator loss. The unrestricted
printed hypotheses allow undefined arithmetic. No convexity is needed.
-/

open Finset
noncomputable section
namespace BanditRL.OnlineLearning
namespace Leader

/-- The regularizer at t plus only the losses before t. -/
def obj {X : Type*} (ψ : ℕ → X → ℝ) (ℓ : ℕ → X → EReal) (t : ℕ) (z : X) : EReal :=
  (ψ t z : EReal) + ∑ i ∈ range t, ℓ i z

/-- All feasible minimizers. A tie leaves more than one possible play. -/
def choices {X : Type*} (V : Set X) (ψ : ℕ → X → ℝ) (ℓ : ℕ → X → EReal)
    (t : ℕ) : Set X :=
  {z | z ∈ V ∧ ∀ u ∈ V, obj ψ ℓ t z ≤ obj ψ ℓ t u}

/-- Algorithm 7.1 through T actual decisions, without the auxiliary terminal minimizer. -/
def play {X : Type*} (V : Set X) (ψ : ℕ → X → ℝ) (ℓ : ℕ → X → EReal)
    (x : ℕ → X) (T : ℕ) : Prop :=
  ∀ t < T, x t ∈ choices V ψ ℓ t

section
variable {X : Type*} {V : Set X} {ψ φ : ℕ → X → ℝ} {ℓ : ℕ → X → EReal}
  {x : ℕ → X} {T : ℕ}

/-- Remark 7.3. Add an arbitrary finite constant at each date. -/
theorem shift (k : ℕ → ℝ) (t : ℕ) :
    choices V (fun i z => ψ i z + k i) ℓ t = choices V ψ ℓ t := by
  have e (z : X) :
      obj (fun i z => ψ i z + k i) ℓ t z = (k t : EReal) + obj ψ ℓ t z := by
    unfold obj
    rw [EReal.coe_add,add_comm (ψ t z : EReal),add_assoc]
  ext z
  simp only [choices,Set.mem_setOf_eq,e,(EReal.addLECancellable_coe (k t)).add_le_add_iff_left]

/-- Existence, terminal independence and translation invariance of the allowed choices. -/
theorem decisions :
  ∀ {X : Type*} (V : Set X) (ψ φ : ℕ → X → ℝ) (ℓ : ℕ → X → EReal) (T : ℕ), V.Nonempty →
    ((∃ x, play V ψ ℓ x T) ↔ ∀ t < T, (choices V ψ ℓ t).Nonempty) ∧
    ((∀ t < T, ψ t = φ t) → ∀ x, play V ψ ℓ x T ↔ play V φ ℓ x T) ∧
    (∀ k : ℕ → ℝ, ∀ t, choices V (fun i z => ψ i z + k i) ℓ t = choices V ψ ℓ t) := by
  intro X V ψ φ ℓ T hV
  refine ⟨⟨?_,?_⟩,?_,shift⟩
  · rintro ⟨x,h⟩ t ht
    exact ⟨x t,h t ht⟩
  · intro h
    classical
    obtain ⟨z,_⟩ := hV
    refine ⟨fun t => if ht : t < T then (h t ht).choose else z,?_⟩
    intro t ht
    simp only [dif_pos ht]
    exact (h t ht).choose_spec
  · intro h x
    have eq (t : ℕ) (ht : t < T) : choices V ψ ℓ t = choices V φ ℓ t := by
      simp only [choices,obj,h t ht]
    exact ⟨fun p t ht => (eq t ht) ▸ (p t ht),fun p t ht => (eq t ht).symm ▸ (p t ht)⟩

end

section
variable {X : Type*} {V : Set X} {ψ φ : ℕ → X → ℝ} {ℓ : ℕ → X → EReal}
  {x : ℕ → X} {T : ℕ}

/-- A prefix free of negative infinity can be negated term by term. -/
theorem losses {f : ℕ → EReal} (h : ∀ i < T, f i ≠ ⊥) :
    (∑ i ∈ range T, f i) ≠ ⊥ ∧
    -(∑ i ∈ range T, f i) = ∑ i ∈ range T, -f i := by
  induction T with
  | zero => simp
  | succ n ih =>
    obtain ⟨hb,he⟩ := ih (fun i hi => h i (by omega))
    have ha := h n (by omega)
    rw [sum_range_succ,sum_range_succ,EReal.neg_add (.inl hb) (.inr ha),
      sub_eq_add_neg,he]
    exact ⟨EReal.add_ne_bot_iff.mpr ⟨hb,ha⟩,rfl⟩

/-- Finite upper bounds on all losses of one point keep its objective below infinity. -/
theorem finite_obj {z : X} (ht : ∀ i < T, ℓ i z ≠ ⊤) :
    obj ψ ℓ T z ≠ ⊤ := by
  apply EReal.add_ne_top (EReal.coe_ne_top _)
  induction T with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    exact EReal.add_ne_top (ih (fun i hi => ht i (by omega))) (ht n (by omega))

/-- A feasible reference with finite losses bounds every attained minimum. -/
theorem min_real (hx : play V ψ ℓ x (T+1)) (h : ∀ i < T, ∀ z, ℓ i z ≠ ⊥)
    (hv : ∃ v ∈ V, ∀ i < T, ℓ i v ≠ ⊤) (t : ℕ) (ht : t ≤ T) :
    ((obj ψ ℓ t (x t)).toReal : EReal) = obj ψ ℓ t (x t) := by
  obtain ⟨v,hv,f⟩ := hv
  have upper := (hx t (by omega)).2 v hv
  have ht' : obj ψ ℓ t v ≠ ⊤ :=
    finite_obj (z := v) (fun i hi => f i (hi.trans_le ht))
  exact EReal.coe_toReal (upper.trans_lt (lt_top_iff_ne_top.mpr ht')).ne
    (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _,
      (losses (T := t) (f := fun i => ℓ i (x t)) (fun i hi => h i (hi.trans_le ht) (x t))).1⟩)

end

section

/-- Telescope the finite sequence of optimal objective values. -/
theorem cancel_chain (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, ((f i : EReal) - (f (i+1) : EReal)) = ((f 0 - f n : ℝ) : EReal) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,← EReal.coe_sub,← EReal.coe_add]
    congr 1
    ring

/-- Cancel the terminal and initial real-valued contributions. -/
theorem collect (a b z : ℝ) (u v : EReal) (hv : v ≠ ⊥) :
    u + -v =
      ((b-a : ℝ) : EReal) + (((a-z : ℝ) : EReal) + u) +
      (z : EReal) - ((b : EReal) + v) := by
  rw [sub_eq_add_neg,EReal.neg_add (.inl (EReal.coe_ne_bot b)) (.inr hv),
    sub_eq_add_neg,← EReal.coe_neg]
  have e : ((b-a : ℝ) : EReal) + ((a-z : ℝ) : EReal) + (z : EReal) +
      ((-b : ℝ) : EReal) = 0 := by
    rw [← EReal.coe_add,← EReal.coe_add,← EReal.coe_add]
    rw [show b-a+(a-z)+z+ -b=0 by ring,EReal.coe_zero]
  calc
    _ = 0 + (u + -v) := (zero_add _).symm
    _ = _ := by rw [← e]; simp only [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]

end

section
variable {X : Type*} {V : Set X} {ψ φ : ℕ → X → ℝ} {ℓ : ℕ → X → EReal}
  {x : ℕ → X} {T : ℕ}

/-- The sum of the objective differences is the initial minimum minus the final one. -/
theorem stability_sum (hx : play V ψ ℓ x (T+1)) (h : ∀ i < T, ∀ z, ℓ i z ≠ ⊥)
    (hv : ∃ v ∈ V, ∀ i < T, ℓ i v ≠ ⊤) :
    ∑ i ∈ range T, (obj ψ ℓ i (x i) - obj ψ ℓ (i+1) (x (i+1))) =
      ((ψ 0 (x 0) - (obj ψ ℓ T (x T)).toReal : ℝ) : EReal) := by
  have l := cancel_chain (fun i => (obj ψ ℓ i (x i)).toReal) T
  have h0 : (obj ψ ℓ 0 (x 0)).toReal = ψ 0 (x 0) := by simp [obj]
  rw [h0] at l
  refine Eq.trans (sum_congr rfl ?_) l
  intro i hi
  have ht := mem_range.mp hi
  rw [min_real hx h hv i ht.le,min_real hx h hv (i+1) ht]

/-- Lemma 7.1 and Remark 7.4 where the extended-real expressions are defined. Set y equal to x for the original charged path. -/
theorem balance :
  ∀ {X : Type*} (V : Set X) (ψ : ℕ → X → ℝ) (ℓ : ℕ → X → EReal)
    (x : ℕ → X) (T : ℕ), play V ψ ℓ x (T+1) →
    (∀ i < T, ∀ z, ℓ i z ≠ ⊥) →
    (∃ v ∈ V, ∀ i < T, ℓ i v ≠ ⊤) →
    IsLeast (ψ 0 '' V) (ψ 0 (x 0)) ∧
    ∀ (y : ℕ → X) (u : X),
    ((∀ i < T, ℓ i (y i) ≠ ⊤) ∨ (∀ i < T, ℓ i u ≠ ⊤)) →
    (∑ i ∈ range T, (ℓ i (y i) - ℓ i u)) =
      ((ψ T u - ψ 0 (x 0) : ℝ) : EReal) +
      (∑ i ∈ range T, (obj ψ ℓ i (x i) - obj ψ ℓ (i+1) (x (i+1)) + ℓ i (y i))) +
      obj ψ ℓ T (x T) - obj ψ ℓ T u := by
  intro X V ψ ℓ x T hx h hv
  constructor
  · obtain ⟨a,b⟩ := hx 0 (by omega)
    refine ⟨⟨_,a,rfl⟩,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    simpa [obj] using b z hz
  · intro y u _defined
    have hsum := losses (T := T) (f := fun i => ℓ i u) (fun i hi => h i hi u)
    have key := collect (ψ 0 (x 0)) (ψ T u) (obj ψ ℓ T (x T)).toReal
      (∑ i ∈ range T, ℓ i (y i)) (∑ i ∈ range T, ℓ i u) hsum.1
    rw [hsum.2,min_real hx h hv T le_rfl] at key
    rw [sum_add_distrib,stability_sum hx h hv]
    conv_lhs =>
      simp only [sub_eq_add_neg,sum_add_distrib]
    exact key

end

section
variable {X : Type*} {V : Set X} {ψ φ : ℕ → X → ℝ} {ℓ : ℕ → X → EReal}
  {x : ℕ → X} {T : ℕ}

/-- Cast the finite sum of real losses to the extended reals. -/
theorem sum_cast (a : ℕ → ℝ) (n : ℕ) :
    ((∑ i ∈ range n, a i : ℝ) : EReal) = ∑ i ∈ range n, (a i : EReal) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,sum_range_succ,EReal.coe_add,ih]

/-- The real-valued specialization uses the common comparator regret definition. -/
theorem real_balance (loss : ℕ → X → ℝ)
    (hx : play V ψ (fun i z => (loss i z : EReal)) x (T+1))
    (y : ℕ → X) (u : X) :
    let F := fun t z => ψ t z + ∑ i ∈ range t, loss i z
    comparatorRegret loss y u T =
      ψ T u - ψ 0 (x 0) +
      (∑ i ∈ range T, (F i (x i) - F (i+1) (x (i+1)) + loss i (y i))) +
      F T (x T) - F T u := by
  intro F
  have h := (balance V ψ (fun i z => (loss i z : EReal)) x T hx
    (fun i _ z => EReal.coe_ne_bot _)
    ⟨x 0,(hx 0 (by omega)).1,fun i _ => EReal.coe_ne_top _⟩).2 y u
    (Or.inr (fun i _ => EReal.coe_ne_top _))
  rw [comparatorRegret_eq_sum]
  apply EReal.coe_eq_coe_iff.mp
  simp only [F,EReal.coe_add,EReal.coe_sub,sum_cast]
  simpa only [obj,EReal.coe_add,EReal.coe_sub] using h

end

section

/-- A nonempty argmin alone permits an infinite minimum. Lean totalization gives opposite infinities on the two sides. -/
theorem infinite_min :
    let V : Set ℝ := {0}
    let ψ := fun (_ : ℕ) (_ : ℝ) => (0:ℝ)
    let ℓ := fun (_ : ℕ) (z : ℝ) => if z = 0 then (⊤:EReal) else 0
    let x := fun _ : ℕ => (0:ℝ)
    play V ψ ℓ x 2 ∧
    (∀ z, ℓ 0 z ≠ ⊥) ∧ obj ψ ℓ 1 (x 1) = ⊤ ∧
    (ℓ 0 (x 0) - ℓ 0 1 = ⊤) ∧
    (((ψ 1 1 - ψ 0 (x 0) : ℝ) : EReal) +
      (obj ψ ℓ 0 (x 0) - obj ψ ℓ 1 (x 1) + ℓ 0 (x 0)) +
      obj ψ ℓ 1 (x 1) - obj ψ ℓ 1 1 = ⊥) := by
  simp [play,choices,obj]
  intro z
  split <;> simp

/-- Two different paths can both obey the same rule on a flat objective. -/
theorem tied :
    let V := Set.Icc (0:ℝ) 1
    let ψ := fun (_ : ℕ) (_ : ℝ) => (0:ℝ)
    let ℓ := fun (_ : ℕ) (_ : ℝ) => (0:EReal)
    play V ψ ℓ (fun _ => 0) 1 ∧ play V ψ ℓ (fun _ => 1) 1 := by
  simp [play,choices,obj]

end

end Leader
end BanditRL.OnlineLearning

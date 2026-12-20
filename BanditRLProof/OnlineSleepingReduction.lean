import BanditRLProof.OnlineBettingReduction

/-!
Orabona, arXiv:1912.13213v10.
Sections 12.2 and 13.8. Sleeping experts with binary activity or confidence weights.
-/

open Finset BanditRL.OnlineLearning
noncomputable section
namespace BanditRL.OnlineExperts

section
variable {d : ℕ}

abbrev BaseLearner (d : ℕ) := (t : ℕ) → (Fin t → Fin d → ℝ) → Fin d → ℝ

def activeLaw (a p : Fin d → ℝ) : Prop :=
  p ∈ stdSimplex ℝ (Fin d) ∧ ∀ i, a i = 0 → p i = 0

def awake (a q z : Fin d → ℝ) := advice q (fun i => a i * z i)

def signal (a p g : Fin d → ℝ) (i : Fin d) :=
  a i * (g i - ∑ j, g j * p j)

def spread (a g : Fin d → ℝ) (R : ℝ) : Prop :=
  ∀ i j, 0 < a i → 0 < a j → g i - g j ≤ R

variable (A : BaseLearner d) (a q g : ℕ → Fin d → ℝ)

def observed (t : ℕ) : Fin d → ℝ :=
  signal (a t) (awake (a t) (q t)
    (A t (fun j => observed j.val))) (g t)
termination_by t
decreasing_by exact j.isLt

def proposal (t : ℕ) := A t (fun j => observed A a q g j.val)

def activePlay (t : ℕ) := awake (a t) (q t) (proposal A a q g t)

def sleepingRegret (p : ℕ → Fin d → ℝ) (u : Fin d → ℝ) (T : ℕ) :=
  ∑ t ∈ range T, ∑ i, u i * a t i * (expertLoss g t (p t) - g t i)
end

section
variable {d : ℕ}

theorem awake_mem {a q : Fin d → ℝ} (hq : activeLaw a q) (z : Fin d → ℝ) :
    activeLaw a (awake a q z) := by
  refine ⟨advice_mem q hq.1 _,?_⟩
  intro i hi
  unfold awake advice
  split
  · simp [hi]
  · exact hq.2 i hi

theorem rescale_awake {a q z : Fin d → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hz : ∀ i, 0 ≤ z i) (i : Fin d) :
    (∑ j, a j * z j) * awake a q z i = a i * z i := by
  have h := scale_advice q (fun j => a j * z j) i
  have e (j) : max (a j * z j) 0 = a j * z j := max_eq_left (mul_nonneg (ha j) (hz j))
  simpa only [posSum,e,awake] using h

/-- The base prediction has exactly zero loss against the centered feedback. -/
theorem signal_zero {a q z : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hq : activeLaw a q) (hz : ∀ i, 0 ≤ z i) (g : Fin d → ℝ) :
    (∑ i, signal a (awake a q z) g i * z i) = 0 := by
  let p := awake a q z
  let y := ∑ j, g j * p j
  have h : ∑ i, (g i - y) * p i = 0 := by
    simp only [sub_mul,sum_sub_distrib,← Finset.mul_sum,(awake_mem hq z).1.2,p,y]
    ring
  calc
    _ = ∑ i, (∑ j, a j * z j) * ((g i - y) * p i) := by
      refine sum_congr rfl fun i _ => ?_
      change a i * (g i - y) * z i = _
      rw [mul_left_comm (∑ j, a j * z j),rescale_awake ha hz]
      ring
    _ = 0 := by rw [← Finset.mul_sum,h,mul_zero]

theorem signal_range {a p g : Fin d → ℝ} {R : ℝ} (hr : 0 ≤ R)
    (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) 1) (hp : activeLaw a p)
    (hs : spread a g R) (i : Fin d) : |signal a p g i| ≤ R := by
  by_cases hi : a i = 0
  · simpa [signal,hi] using hr
  have hpos := lt_of_le_of_ne (ha i).1 (Ne.symm hi)
  have he : g i - (∑ j, g j * p j) = ∑ j, (g i - g j) * p j := by
    simp only [sub_mul,sum_sub_distrib,← Finset.mul_sum,hp.1.2,mul_one]
  rw [signal,he,abs_mul,abs_of_nonneg (ha i).1]
  refine (mul_le_of_le_one_left (abs_nonneg _) (ha i).2).trans ?_
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, R * p j := by
      refine sum_le_sum fun j _ => ?_
      by_cases hj : a j = 0
      · simp [hp.2 j hj]
      have hpos' := lt_of_le_of_ne (ha j).1 (Ne.symm hj)
      rw [abs_mul,abs_of_nonneg (hp.1.1 j)]
      exact mul_le_mul_of_nonneg_right
        (abs_le.mpr ⟨by linarith [hs j i hpos' hpos],hs i j hpos hpos'⟩) (hp.1.1 j)
    _ = _ := by rw [← Finset.mul_sum,hp.1.2,mul_one]
end

section
variable {d : ℕ}

/-- Normalize the masked weights, with an active distribution at zero mass. -/
theorem awake_rule {a q z : Fin d → ℝ} (ha : ∀ i, 0 ≤ a i) (hz : ∀ i, 0 ≤ z i)
    (i : Fin d) : awake a q z i =
    if (∑ j, a j * z j) = 0 then q i else a i * z i / (∑ j, a j * z j) := by
  have h (j) : max (a j * z j) 0 = a j * z j := max_eq_left (mul_nonneg (ha j) (hz j))
  have hn : 0 ≤ ∑ j, a j * z j := sum_nonneg fun j _ => mul_nonneg (ha j) (hz j)
  simp only [awake,advice,posSum,h]
  split
  · rename_i hi
    rw [if_neg hi.ne']
  · rename_i hi
    rw [if_pos (le_antisymm (le_of_not_gt hi) hn)]

variable (A : BaseLearner d) (a q g : ℕ → Fin d → ℝ)

theorem read_signal (t : ℕ) :
    observed A a q g t = signal (a t) (activePlay A a q g t) (g t) := by
  rw [observed]
  rfl

/-- The proposal precedes the activity announcement. Only the play needs the current mask and fallback. -/
theorem sleep_past (t : ℕ) (a' q' g' : ℕ → Fin d → ℝ)
    (h : ∀ j < t, a j = a' j ∧ q j = q' j ∧ g j = g' j) :
    proposal A a q g t = proposal A a' q' g' t ∧
    (a t = a' t → q t = q' t → activePlay A a q g t = activePlay A a' q' g' t) := by
  have e (k : ℕ) (hk : k ≤ t) : proposal A a q g k = proposal A a' q' g' k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      unfold proposal
      apply congrArg (A k)
      funext j
      obtain ⟨ha,hq,hg⟩ := h j.val (lt_of_lt_of_le j.isLt hk)
      rw [read_signal,read_signal,activePlay,activePlay,ha,hq,hg,ih j.val j.isLt (j.isLt.le.trans hk)]
  refine ⟨e t le_rfl,?_⟩
  intro ha hq
  rw [activePlay,activePlay,ha,hq,e t le_rfl]

theorem sleep_round (hz : ∀ t h i, 0 ≤ A t h i) (t : ℕ)
    (ha : ∀ i, 0 ≤ a t i) (hq : activeLaw (a t) (q t)) :
    activeLaw (a t) (activePlay A a q g t) ∧
    (∀ i, observed A a q g t i = a t i * (g t i - expertLoss g t (activePlay A a q g t))) ∧
    (∑ i, observed A a q g t i * proposal A a q g t i) = 0 := by
  rw [read_signal]
  exact ⟨awake_mem hq _,fun _ => rfl,signal_zero ha hq (hz t _) (g t)⟩

theorem sleep_range {T : ℕ} (ha : ∀ t < T, ∀ i, a t i ∈ Set.Icc (0:ℝ) 1)
    (hq : ∀ t < T, activeLaw (a t) (q t))
    (R : ℝ) (hr : 0 ≤ R) (hs : ∀ t < T, spread (a t) (g t) R) :
    ∀ t < T, ∀ i, |observed A a q g t i| ≤ R := by
  intro t ht i
  rw [read_signal]
  exact signal_range hr (ha t ht) (awake_mem (hq t ht) _) (hs t ht) i

/-- The two regrets agree even without a unit mass restriction on the comparator. -/
theorem sleep_equal {T : ℕ} (hz : ∀ t h i, 0 ≤ A t h i)
    (ha : ∀ t < T, ∀ i, a t i ∈ Set.Icc (0:ℝ) 1)
    (hq : ∀ t < T, activeLaw (a t) (q t)) (u : Fin d → ℝ) :
    let y := observed A a q g
    let z := proposal A a q g
    sleepingRegret a g (activePlay A a q g) u T =
      (∑ t ∈ range T, ∑ i, y t i * (z t i - u i)) ∧
    sleepingRegret a g (activePlay A a q g) u T = comparatorRegret (expertLoss y) z u T := by
  intro y z
  have e : sleepingRegret a g (activePlay A a q g) u T = comparatorRegret (expertLoss y) z u T := by
    unfold sleepingRegret comparatorRegret
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun t ht => ?_
    have h := mem_range.mp ht
    obtain ⟨_,he,hzero⟩ := sleep_round A a q g hz t (fun i => (ha t h i).1) (hq t h)
    unfold expertLoss y z
    rw [hzero,zero_sub,← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [he]
    unfold expertLoss
    ring
  refine ⟨e.trans ?_,e⟩
  simp only [comparatorRegret,expertLoss,mul_sub,sum_sub_distrib]
end

section
variable {d : ℕ}
variable (A : BaseLearner d) (a q g : ℕ → Fin d → ℝ)

/-- Theorem 12.13 and Problem 12.3. The base guarantee must cover the chosen comparator class. -/
theorem sleep_transfer {T : ℕ} (hz : ∀ t h i, 0 ≤ A t h i)
    (ha : ∀ t < T, ∀ i, a t i ∈ Set.Icc (0:ℝ) 1)
    (hq : ∀ t < T, activeLaw (a t) (q t))
    (B : (Fin d → ℝ) → ℝ)
    (hb : ∀ u : Fin d → ℝ, (∀ i, 0 ≤ u i) →
      comparatorRegret (expertLoss (observed A a q g)) (proposal A a q g) u T ≤ B u) :
    ∀ u : Fin d → ℝ, (∀ i, 0 ≤ u i) →
      sleepingRegret a g (activePlay A a q g) u T ≤ B u := by
  intro u hu
  rw [(sleep_equal A a q g hz ha hq u).2]
  exact hb u hu

theorem sleep_single (p : ℕ → Fin d → ℝ) (T : ℕ) (i : Fin d) :
    sleepingRegret a g p (fun j => if j = i then 1 else 0) T =
      ∑ t ∈ range T, a t i * (expertLoss g t (p t) - g t i) := by
  unfold sleepingRegret
  refine sum_congr rfl fun t _ => ?_
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem all_awake (p : ℕ → Fin d → ℝ) (T : ℕ)
    (ha : ∀ t < T, ∀ i, a t i = 1) (u : Fin d → ℝ) (hu : u ∈ stdSimplex ℝ (Fin d)) :
    sleepingRegret a g p u T = comparatorRegret (expertLoss g) p u T := by
  unfold sleepingRegret comparatorRegret
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun t ht => ?_
  simp only [ha t (mem_range.mp ht),mul_one,mul_sub,sum_sub_distrib,← Finset.sum_mul,hu.2,one_mul]
  unfold expertLoss
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _
end

section
variable {d : ℕ}

def activeSet (a : Fin d → ℝ) := univ.filter fun i => 0 < a i

def uniformActive (a : Fin d → ℝ) (i : Fin d) :=
  if 0 < a i then 1 / ((activeSet a).card:ℝ) else 0

variable (A : BaseLearner d) (a q g : ℕ → Fin d → ℝ)
end

section
variable {d : ℕ}

/-- The uniform fallback in Algorithm 13.5 exists exactly when some activity is positive. -/
theorem uniform_active_iff (b : Fin d → ℝ) :
    (∃ i, 0 < b i) ↔ activeLaw b (uniformActive b) := by
  constructor
  · rintro ⟨i,hi⟩
    have hp : 0 < (activeSet b).card := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    have h : 0 < ((activeSet b).card:ℝ) := by exact_mod_cast hp
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro j
      unfold uniformActive
      split <;> positivity
    · unfold uniformActive
      rw [← sum_filter]
      change (∑ _i ∈ activeSet b, 1 / ((activeSet b).card:ℝ)) = _
      rw [sum_const,nsmul_eq_mul,mul_one_div,div_self h.ne']
    · intro j hj
      simp [uniformActive,hj]
  · intro h
    by_contra! he
    have hs := h.1.2
    simp [uniformActive,fun i => not_lt.mpr (he i)] at hs

theorem fallback_exists (b : Fin d → ℝ) (hb : ∀ i, 0 ≤ b i) :
    (∃ i, 0 < b i) ↔ ∃ p, activeLaw b p := by
  refine ⟨fun h => ⟨_,(uniform_active_iff b).mp h⟩,?_⟩
  rintro ⟨p,hp⟩
  by_contra! he
  have hz (i) : p i = 0 := hp.2 i (le_antisymm (he i) (hb i))
  have hs := hp.1.2
  simp [hz] at hs

variable (A : BaseLearner d) (a q g : ℕ → Fin d → ℝ)

/-- Remark 12.14 with the original comparator class preserved. -/
theorem simplex_sleep {T : ℕ} (hz : ∀ t h, A t h ∈ stdSimplex ℝ (Fin d))
    (ha : ∀ t < T, ∀ i, a t i ∈ Set.Icc (0:ℝ) 1)
    (hq : ∀ t < T, activeLaw (a t) (q t)) :
    (∀ t < T, activeLaw (a t) (activePlay A a q g t)) ∧
    ∀ B : (Fin d → ℝ) → ℝ,
      (∀ u ∈ stdSimplex ℝ (Fin d),
        comparatorRegret (expertLoss (observed A a q g)) (proposal A a q g) u T ≤ B u) →
      ∀ u ∈ stdSimplex ℝ (Fin d), sleepingRegret a g (activePlay A a q g) u T ≤ B u := by
  refine ⟨fun t ht => awake_mem (hq t ht) _,?_⟩
  intro B hb u hu
  rw [(sleep_equal A a q g (fun t h => (hz t h).1) ha hq u).2]
  exact hb u hu
end

end BanditRL.OnlineExperts

import BanditRLProof.OnlineSleepingReduction
import BanditRLProof.OnlineRayReduction
import BanditRLProof.OnlineSkippingKT

/-!
Orabona, arXiv:1912.13213v10, pp. 222–223. Algorithm 13.5. Each coordinate runs KT on its own nonzero surrogate slopes.
-/

open Finset BanditRL.OnlineKT
noncomputable section
namespace BanditRL.OnlineExperts

section
variable {d : ℕ}

/-- Project the centered signal on a coordinate using only its earlier surrogate slopes. -/
def processed (c R : ℝ) (y : ℕ → ℝ) (t : ℕ) : ℝ :=
  raySlope (skipPlay c R (fun j => if _h : j < t then processed c R y j else 0) t) (y t)
termination_by t

def sleeper (ε : Fin d → ℝ) (R : ℝ) : BaseLearner d :=
  fun t h i => max (skipPlay (ε i) R
    (processed (ε i) R (fun j => if hj : j < t then h ⟨j,hj⟩ i else 0)) t) 0

/-- Comparator term before applying the common loss scale. -/
def charge (c u n : ℝ) :=
  u * Real.sqrt (2 * n * Real.log (1 + Real.exp 1 * u * n / c))

variable (ε : Fin d → ℝ) (R : ℝ) (a g : ℕ → Fin d → ℝ)

def awakeFeedback := observed (sleeper ε R) a (fun t => uniformActive (a t)) g

def awakePrediction := activePlay (sleeper ε R) a (fun t => uniformActive (a t)) g

def awakeSlopes (i : Fin d) := processed (ε i) R (fun t => awakeFeedback ε R a g t i)

def rawStake (t : ℕ) (i : Fin d) := skipPlay (ε i) R (awakeSlopes ε R a g i) t
end

section
variable {d : ℕ}

theorem process_step (c R : ℝ) (y : ℕ → ℝ) (t : ℕ) :
    processed c R y t = raySlope (skipPlay c R (processed c R y) t) (y t) := by
  rw [processed]
  congr 1
  apply skip_past
  intro j hj
  simp [hj]

theorem process_past (c R : ℝ) (y y' : ℕ → ℝ) (T : ℕ) (h : ∀ j < T, y j = y' j) :
    ∀ t < T, processed c R y t = processed c R y' t := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    have he := skip_past c R (processed c R y) t (processed c R y')
      (fun j hj => ih j hj (lt_trans hj ht))
    rw [process_step,process_step c R y' t, he, h t ht]

variable (ε : Fin d → ℝ) (R : ℝ) (a g : ℕ → Fin d → ℝ)

theorem sleeper_nonneg (t : ℕ) (h : Fin t → Fin d → ℝ) (i : Fin d) :
    0 ≤ sleeper ε R t h i := le_max_right _ _

/-- The history-based learner agrees with the recursive scalar tape at each date. -/
theorem stake_link (t : ℕ) (i : Fin d) :
    proposal (sleeper ε R) a (fun j => uniformActive (a j)) g t i =
      max (rawStake ε R a g t i) 0 := by
  unfold proposal sleeper rawStake awakeSlopes awakeFeedback
  apply congrArg (fun v : ℝ => max v 0)
  apply skip_past
  apply process_past
  intro j hj
  simp only [dif_pos hj]
  rfl

/-- Predictions read the current mask only after the raw stakes are fixed. -/
theorem stake_past (a' g' : ℕ → Fin d → ℝ) (t : ℕ) (h : ∀ j < t, a j = a' j ∧ g j = g' j) :
    rawStake ε R a g t = rawStake ε R a' g' t ∧
    (a t = a' t → awakePrediction ε R a g t = awakePrediction ε R a' g' t) := by
  have play (k : ℕ) (hk : k ≤ t) (ha : a k = a' k) :
      awakePrediction ε R a g k = awakePrediction ε R a' g' k := by
    apply (sleep_past (sleeper ε R) a (fun j => uniformActive (a j)) g k
      a' (fun j => uniformActive (a' j)) g' ?_).2 ha (congrArg uniformActive ha)
    intro j hj
    obtain ⟨e,f⟩ := h j (lt_of_lt_of_le hj hk)
    exact ⟨e,congrArg uniformActive e,f⟩
  refine ⟨?_,play t le_rfl⟩
  funext i
  unfold rawStake awakeSlopes
  apply skip_past
  apply process_past
  intro j hj
  obtain ⟨e,f⟩ := h j hj
  have hp := play j hj.le e
  unfold awakePrediction at hp
  unfold awakeFeedback
  rw [read_signal,read_signal,hp,e,f]
end

section
variable {d : ℕ}

theorem binary_conf {b : Fin d → ℝ} (hb : ∀ i, b i = 0 ∨ b i = 1) (i : Fin d) :
    b i ∈ Set.Icc (0:ℝ) 1 := by
  rcases hb i with h|h <;> simp [h]

theorem uniform_binary {b : Fin d → ℝ} (hp : ∃ i, b i = 1) :
    activeLaw b (uniformActive b) := by
  obtain ⟨i,hi⟩ := hp
  exact (uniform_active_iff b).mp ⟨i,by rw [hi]; exact zero_lt_one⟩

variable (ε : Fin d → ℝ) (R : ℝ) (a g : ℕ → Fin d → ℝ)

/-- Algorithm 13.5. The uniform branch uses the active experts even when all their stakes are nonpositive. -/
theorem stake_round (t : ℕ) (hR : 0 < R) (ha : ∀ i, a t i = 0 ∨ a t i = 1)
    (hp : ∃ i, a t i = 1) (hs : spread (a t) (g t) R) :
    let p := awakePrediction ε R a g
    let z := rawStake ε R a g
    let y := awakeFeedback ε R a g
    let f := awakeSlopes ε R a g
    activeLaw (a t) (p t) ∧ ∀ i,
      z t i = -(∑ j ∈ range t, f i j) / (((ticks (f i) t : ℝ)+1)*R) *
        (ε i - ∑ j ∈ range t, f i j / R * z j i) ∧
      (let S := ∑ j, a t j * max (z t j) 0
       p t i = if S = 0 then uniformActive (a t) i else a t i * max (z t i) 0 / S) ∧
      y t i = a t i * (g t i - expertLoss g t (p t)) ∧
      f i t = raySlope (z t i) (y t i) ∧ |f i t| ≤ R ∧ (a t i = 0 → f i t = 0) := by
  intro p z y f
  have hn := fun i => (binary_conf ha i).1
  obtain ⟨hlaw,hfeedback,_⟩ := sleep_round (sleeper ε R) a (fun j => uniformActive (a j)) g
    (sleeper_nonneg ε R) t hn (uniform_binary hp)
  refine ⟨hlaw,?_⟩
  intro i
  have he : f i t = raySlope (z t i) (y t i) :=
    process_step (ε i) R (fun j => y j i) t
  have hy : |y t i| ≤ R := by
    unfold y awakeFeedback
    rw [read_signal]
    exact signal_range hR.le (binary_conf ha) hlaw hs i
  refine ⟨skip_update (ε i) R (f i) t,?_,hfeedback i,he,?_,?_⟩
  · have hprop : proposal (sleeper ε R) a (fun j => uniformActive (a j)) g t =
        fun i => max (z t i) 0 := funext (stake_link ε R a g t)
    unfold p awakePrediction activePlay
    rw [hprop]
    exact awake_rule hn (fun _ => le_max_right _ _) i
  · rw [he]
    exact (ray_bound _ _).1.trans hy
  · intro hz
    have hzero : y t i = 0 := (hfeedback i).trans (by rw [hz,zero_mul])
    rw [he,hzero]
    simp [raySlope]

theorem ticks_active (f b : ℕ → ℝ) (T : ℕ) (hb : ∀ t < T, b t = 0 ∨ b t = 1)
    (h : ∀ t < T, b t = 0 → f t = 0) : (ticks f T : ℝ) ≤ ∑ t ∈ range T, b t := by
  unfold ticks
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro t ht
  have hm := mem_range.mp ht
  rcases hb t hm with e|e
  · simp [e,h t hm e]
  · rw [e]
    split <;> simp
end

section
theorem charge_mono {c u n m : ℝ} (hc : 0 < c) (hu : 0 ≤ u) (hn : 0 ≤ n) (hm : n ≤ m) :
    charge c u n ≤ charge c u m := by
  have h : 1 ≤ 1 + Real.exp 1 * u * n / c := le_add_of_nonneg_right (by positivity)
  have hlog : Real.log (1 + Real.exp 1 * u * n / c) ≤
      Real.log (1 + Real.exp 1 * u * m / c) := by
    apply Real.log_le_log (lt_of_lt_of_le zero_lt_one h)
    gcongr
  unfold charge
  apply mul_le_mul_of_nonneg_left _ hu
  apply Real.sqrt_le_sqrt
  exact mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num)) hlog
    (Real.log_nonneg h) (mul_nonneg (by norm_num) (hn.trans hm))

theorem charge_basis {d : ℕ} (ε b : Fin d → ℝ) (i : Fin d) :
    (∑ j, charge (ε j) (if j = i then 1 else 0) (b j)) = charge (ε i) 1 (b i) := by
  rw [sum_eq_single i]
  · simp
  · intro j _ h
    simp [h,charge]
  · simp

/-- Pass through the ray surrogate and apply scalar KT at the nonzero clock. -/
theorem axis_regret (c R : ℝ) (y : ℕ → ℝ) (T : ℕ) (hc : 0 < c) (hR : 0 < R)
    (hb : ∀ t < T, |processed c R y t| ≤ R) (u : ℝ) (hu : 0 ≤ u) :
    let f := processed c R y
    let z := skipPlay c R f
    (∑ t ∈ range T, y t * (max (z t) 0 - u)) ≤
      R * charge c u (ticks f T) + R * c := by
  intro f z
  calc
    _ ≤ ∑ t ∈ range T, f t * (z t - u) := by
      apply sum_le_sum
      intro t _
      have he : f t = raySlope (z t) (y t) := process_step c R y t
      rw [he]
      exact ray_linear _ _ _ hu
    _ ≤ _ := by
      have h := skip_regret c R f T hc hR hb u
      rw [abs_of_nonneg hu] at h
      refine h.trans_eq ?_
      unfold charge
      ring
end

section
variable {d : ℕ} (ε : Fin d → ℝ) (R : ℝ) (a g : ℕ → Fin d → ℝ)
variable (T : ℕ)

theorem sleeper_cost (hc : ∀ i, 0 < ε i) (hR : 0 < R)
    (ha : ∀ t < T, ∀ i, a t i = 0 ∨ a t i = 1) (hp : ∀ t < T, ∃ i, a t i = 1)
    (hb : ∀ t < T, ∀ i, |awakeSlopes ε R a g i t| ≤ R)
    (u : Fin d → ℝ) (hu : ∀ i, 0 ≤ u i) :
    sleepingRegret a g (awakePrediction ε R a g) u T ≤
      R * (∑ i, charge (ε i) (u i) (ticks (awakeSlopes ε R a g i) T)) + R * ∑ i, ε i := by
  have he := (sleep_equal (sleeper ε R) a (fun t => uniformActive (a t)) g
    (sleeper_nonneg ε R) (fun t ht => binary_conf (ha t ht))
    (fun t ht => uniform_binary (hp t ht)) u).1
  unfold awakePrediction
  rw [he, sum_comm, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp_rw [stake_link]
  exact axis_regret (ε i) R (fun t => awakeFeedback ε R a g t i) T (hc i) hR
    (fun t ht => hb t ht i) (u i) (hu i)

/-- Algorithm 13.5 and its two regret bounds. A unit comparator still pays all initial capitals. -/
theorem awake_results :
  (∀ (a' g' : ℕ → Fin d → ℝ) (t : ℕ), (∀ j < t, a j = a' j ∧ g j = g' j) →
    rawStake ε R a g t = rawStake ε R a' g' t ∧
    (a t = a' t → awakePrediction ε R a g t = awakePrediction ε R a' g' t)) ∧
  ((∀ i, 0 < ε i) → 0 < R → ∀ T : ℕ, (∀ t < T, ∀ i, a t i = 0 ∨ a t i = 1) →
    (∀ t < T, ∃ i, a t i = 1) → (∀ t < T, spread (a t) (g t) R) →
    let p := awakePrediction ε R a g
    let z := rawStake ε R a g
    let y := awakeFeedback ε R a g
    let f := awakeSlopes ε R a g
    let N := fun i => (ticks (f i) T : ℝ)
    let B := fun i => ∑ t ∈ range T, a t i
    (∀ t < T, activeLaw (a t) (p t) ∧ ∀ i,
      z t i = -(∑ j ∈ range t, f i j) / (((ticks (f i) t : ℝ)+1)*R) *
        (ε i - ∑ j ∈ range t, f i j / R * z j i) ∧
      (let S := ∑ j, a t j * max (z t j) 0
       p t i = if S = 0 then uniformActive (a t) i else a t i * max (z t i) 0 / S) ∧
      y t i = a t i * (g t i - expertLoss g t (p t)) ∧
      f i t = raySlope (z t i) (y t i) ∧ |f i t| ≤ R ∧ (a t i = 0 → f i t = 0)) ∧
    (∀ i, N i ≤ B i) ∧
    (∀ u : Fin d → ℝ, (∀ i, 0 ≤ u i) →
      sleepingRegret a g p u T ≤ R * (∑ i, charge (ε i) (u i) (N i)) + R * ∑ i, ε i ∧
      sleepingRegret a g p u T ≤ R * (∑ i, charge (ε i) (u i) (B i)) + R * ∑ i, ε i) ∧
    ∀ i, (∑ t ∈ range T, a t i * (expertLoss g t (p t) - g t i)) ≤
      R * charge (ε i) 1 (B i) + R * ∑ j, ε j) := by
  refine ⟨stake_past ε R a g,?_⟩
  intro hc hR H ha hp hs p z y f N B
  have hround := fun t (ht : t < H) =>
    stake_round ε R a g t hR (ha t ht) (hp t ht) (hs t ht)
  have hb : ∀ t < H, ∀ i, |f i t| ≤ R :=
    fun t ht i => ((hround t ht).2 i).2.2.2.2.1
  have hn (i : Fin d) : N i ≤ B i :=
    ticks_active (f i) (fun t => a t i) H (fun t ht => ha t ht i)
      (fun t ht => ((hround t ht).2 i).2.2.2.2.2)
  have hvec (u : Fin d → ℝ) (hu : ∀ i, 0 ≤ u i) :
      sleepingRegret a g p u H ≤ R * (∑ i, charge (ε i) (u i) (B i)) + R * ∑ i, ε i := by
    apply (sleeper_cost ε R a g H hc hR ha hp hb u hu).trans
    refine add_le_add ?_ le_rfl
    apply mul_le_mul_of_nonneg_left _ hR.le
    exact sum_le_sum fun i _ => charge_mono (hc i) (hu i) (Nat.cast_nonneg _) (hn i)
  refine ⟨hround,hn,fun u hu => ⟨sleeper_cost ε R a g H hc hR ha hp hb u hu,hvec u hu⟩,?_⟩
  intro i
  have hu : ∀ j : Fin d, (0:ℝ) ≤ if j = i then 1 else 0 := by
    intro j
    split <;> simp
  have h := hvec _ hu
  rw [sleep_single,charge_basis] at h
  exact h
end

end BanditRL.OnlineExperts

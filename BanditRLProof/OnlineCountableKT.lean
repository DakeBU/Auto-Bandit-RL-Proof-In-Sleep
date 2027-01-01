import BanditRLProof.OnlineSleepingKT

/-!
Orabona, arXiv:1912.13213v10, pp. 223–224. Remark 13.16. Only the proof uses the finite union of active sets.
-/

open Finset BanditRL.OnlineKT
noncomputable section
namespace BanditRL.OnlineExperts

section
def localPlay (s : Finset ℕ) (z : ℕ → ℝ) (i : ℕ) :=
  let m := ∑ j ∈ s, max (z j) 0
  if i ∈ s then if m = 0 then 1 / (s.card : ℝ) else max (z i) 0 / m else 0

def localMean (s : Finset ℕ) (g p : ℕ → ℝ) := ∑ j ∈ s, g j * p j

def localSignal (s : Finset ℕ) (g p : ℕ → ℝ) (i : ℕ) :=
  if i ∈ s then g i - localMean s g p else 0

def visits (S : ℕ → Finset ℕ) (T i : ℕ) :=
  ∑ t ∈ range T, if i ∈ S t then (1:ℝ) else 0

variable (ε : ℕ → ℝ) (R : ℝ) (S : ℕ → Finset ℕ) (g : ℕ → ℕ → ℝ)

/-- The current finite active set suffices for the entire feedback calculation. -/
def streamFeed (t : ℕ) : ℕ → ℝ :=
  localSignal (S t) (g t) (localPlay (S t) (fun i =>
    skipPlay (ε i) R (processed (ε i) R
      (fun j => if _hj : j < t then streamFeed j i else 0)) t))
termination_by t

def streamSlopes (i : ℕ) := processed (ε i) R (fun t => streamFeed ε R S g t i)

def streamStake (t i : ℕ) := skipPlay (ε i) R (streamSlopes ε R S g i) t

def streamPlay (t : ℕ) := localPlay (S t) (streamStake ε R S g t)
end

section
theorem local_law (s : Finset ℕ) (z : ℕ → ℝ) (hs : s.Nonempty) :
    (∑ i ∈ s, localPlay s z i) = 1 ∧
    ∀ i, 0 ≤ localPlay s z i ∧ (i ∉ s → localPlay s z i = 0) := by
  let m := ∑ j ∈ s, max (z j) 0
  have hm : 0 ≤ m := sum_nonneg fun _ _ => le_max_right _ _
  constructor
  · by_cases hz : m = 0
    · have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
      calc
        _ = ∑ _i ∈ s, 1 / (s.card : ℝ) := by
          apply sum_congr rfl
          intro i hi
          exact (if_pos hi).trans (if_pos hz)
        _ = 1 := by rw [sum_const,nsmul_eq_mul,mul_one_div,div_self hc]
    · calc
        _ = ∑ i ∈ s, max (z i) 0 / m := by
          apply sum_congr rfl
          intro i hi
          exact (if_pos hi).trans (if_neg hz)
        _ = 1 := by rw [← sum_div]; exact div_self hz
  · intro i
    constructor
    · change 0 ≤ if i ∈ s then if m = 0 then 1 / (s.card : ℝ) else max (z i) 0 / m else 0
      split_ifs <;> positivity
    · intro hi
      exact if_neg hi

theorem local_cancel (s : Finset ℕ) (z g : ℕ → ℝ) :
    (∑ i ∈ s, localSignal s g (localPlay s z) i * max (z i) 0) = 0 := by
  let m := ∑ j ∈ s, max (z j) 0
  have hm : 0 ≤ m := sum_nonneg fun _ _ => le_max_right _ _
  have weight (i : ℕ) (hi : i ∈ s) : localPlay s z i * m = max (z i) 0 := by
    by_cases h : m = 0
    · have he : max (z i) 0 ≤ m :=
        single_le_sum (f := fun j => max (z j) 0) (fun j _ => le_max_right _ _) hi
      rw [h,mul_zero]
      exact le_antisymm (le_max_right _ _) (he.trans_eq h)
    · have hp : localPlay s z i = max (z i) 0 / m :=
        (if_pos hi).trans (if_neg h)
      rw [hp,div_mul_cancel₀ _ h]
  calc
    _ = ∑ i ∈ s, (g i * localPlay s z i * m - localMean s g (localPlay s z) * max (z i) 0) := by
      apply sum_congr rfl
      intro i hi
      rw [localSignal, if_pos hi, sub_mul,mul_assoc,weight i hi]
    _ = 0 := by
      rw [sum_sub_distrib,← sum_mul,← mul_sum]
      exact sub_self _

theorem local_span (s : Finset ℕ) (z g : ℕ → ℝ) (hs : s.Nonempty)
    {R : ℝ} (hr : 0 < R) (h : ∀ i ∈ s, ∀ j ∈ s, g i - g j ≤ R) (i : ℕ) :
    |localSignal s g (localPlay s z) i| ≤ R := by
  obtain ⟨hm,hp⟩ := local_law s z hs
  by_cases hi : i ∈ s
  · have he : localSignal s g (localPlay s z) i =
        ∑ j ∈ s, (g i - g j) * localPlay s z j := by
      simp only [localSignal, if_pos hi, localMean, sub_mul,sum_sub_distrib,← mul_sum,hm,mul_one]
    rw [he]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ j ∈ s, R * localPlay s z j := by
        refine sum_le_sum fun j hj => ?_
        rw [abs_mul,abs_of_nonneg (hp j).1]
        exact mul_le_mul_of_nonneg_right
          (abs_le.mpr ⟨by linarith [h j hj i hi],h i hi j hj⟩) (hp j).1
      _ = _ := by rw [← mul_sum, hm,mul_one]
  · simpa [localSignal,hi] using hr.le
end

section
variable (ε : ℕ → ℝ) (R : ℝ) (S : ℕ → Finset ℕ) (g : ℕ → ℕ → ℝ)

theorem stream_read (t : ℕ) :
    streamFeed ε R S g t = localSignal (S t) (g t) (streamPlay ε R S g t) := by
  rw [streamFeed]
  apply congrArg (localSignal (S t) (g t))
  apply congrArg (localPlay (S t))
  funext i
  unfold streamStake streamSlopes
  apply skip_past
  apply process_past
  intro j hj
  simp [hj]

/-- The union of future active sets is unavailable to the predictor. -/
theorem stream_past (S' : ℕ → Finset ℕ) (g' : ℕ → ℕ → ℝ) (t : ℕ)
    (h : ∀ j < t, S j = S' j ∧ g j = g' j) :
    streamStake ε R S g t = streamStake ε R S' g' t ∧
    (S t = S' t → streamPlay ε R S g t = streamPlay ε R S' g' t) := by
  have he (k : ℕ) (hk : k ≤ t) : streamStake ε R S g k = streamStake ε R S' g' k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      funext i
      unfold streamStake streamSlopes
      apply skip_past
      apply process_past
      intro j hj
      obtain ⟨ha,hg⟩ := h j (lt_of_lt_of_le hj hk)
      rw [stream_read,stream_read,streamPlay,streamPlay,ha,hg,ih j hj (hj.le.trans hk)]
  refine ⟨he t le_rfl,?_⟩
  intro ha
  rw [streamPlay,streamPlay,ha,he t le_rfl]

theorem stream_clock (T i : ℕ) : (ticks (streamSlopes ε R S g i) T : ℝ) ≤ visits S T i := by
  unfold visits
  apply ticks_active
  · intro t _
    split <;> simp
  · intro t _ h
    have hn : i ∉ S t := by simpa using h
    unfold streamSlopes
    rw [process_step,stream_read]
    simp [localSignal,hn,raySlope]
end

section
variable (ε : ℕ → ℝ) (R : ℝ) (S : ℕ → Finset ℕ) (g : ℕ → ℕ → ℝ)

theorem stream_round (t : ℕ) (hr : 0 < R) (hs : (S t).Nonempty)
    (h : ∀ i ∈ S t, ∀ j ∈ S t, g t i - g t j ≤ R) :
    let p := streamPlay ε R S g
    let z := streamStake ε R S g
    let f := streamSlopes ε R S g
    let y := streamFeed ε R S g
    (∑ i ∈ S t, p t i) = 1 ∧ ∀ i,
      0 ≤ p t i ∧ (i ∉ S t → p t i = 0) ∧
      z t i = -(∑ j ∈ range t, f i j) / (((ticks (f i) t : ℝ)+1)*R) *
        (ε i - ∑ j ∈ range t, f i j / R * z j i) ∧
      y t i = localSignal (S t) (g t) (p t) i ∧
      f i t = raySlope (z t i) (y t i) ∧ |f i t| ≤ R ∧ (i ∉ S t → f i t = 0) := by
  intro p z f y
  obtain ⟨hm,hp⟩ := local_law (S t) (z t) hs
  refine ⟨hm,?_⟩
  intro i
  have he : y t i = localSignal (S t) (g t) (p t) i := congrFun (stream_read ε R S g t) i
  have hf : f i t = raySlope (z t i) (y t i) :=
    process_step (ε i) R (fun j => y j i) t
  refine ⟨(hp i).1,(hp i).2,skip_update (ε i) R (f i) t,he,hf,?_,?_⟩
  · rw [hf,he]
    exact (ray_bound _ _).1.trans (local_span (S t) (z t) (g t) hs hr h i)
  · intro hi
    rw [hf,he]
    simp [localSignal,hi,raySlope]
end

section
def visited (S : ℕ → Finset ℕ) (T : ℕ) := (range T).biUnion S

theorem visited_sub (S : ℕ → Finset ℕ) {t T : ℕ} (h : t < T) :
    S t ⊆ visited S T :=
  fun _ hi => mem_biUnion.mpr ⟨t,mem_range.mpr h,hi⟩

/-- Every expert outside the finite union contributes zero, even for nonsummable comparator weights. -/
theorem visited_charge (ε u : ℕ → ℝ) (S : ℕ → Finset ℕ) (T : ℕ) :
    Summable (fun i => charge (ε i) (u i) (visits S T i)) ∧
    (∑' i, charge (ε i) (u i) (visits S T i)) =
      ∑ i ∈ visited S T, charge (ε i) (u i) (visits S T i) := by
  have h (i : ℕ) (hi : i ∉ visited S T) : charge (ε i) (u i) (visits S T i) = 0 := by
    have hv : visits S T i = 0 := by
      apply sum_eq_zero
      intro t ht
      exact if_neg (fun hm => hi (visited_sub S (mem_range.mp ht) hm))
    simp [charge,hv]
  exact ⟨summable_of_ne_finset_zero h, tsum_eq_sum h⟩

theorem local_compare (s v : Finset ℕ) (hv : s ⊆ v) (z g u : ℕ → ℝ) :
    (∑ i ∈ s, u i * (localMean s g (localPlay s z) - g i)) =
      ∑ i ∈ v, localSignal s g (localPlay s z) i * (max (z i) 0 - u i) := by
  let y := localSignal s g (localPlay s z)
  calc
    _ = ∑ i ∈ s, -(y i * u i) := by
      apply sum_congr rfl
      intro i hi
      simp only [y,localSignal,if_pos hi]
      ring
    _ = ∑ i ∈ s, y i * (max (z i) 0 - u i) := by
      simp only [sum_neg_distrib,mul_sub,sum_sub_distrib]
      rw [show (∑ i ∈ s, y i * max (z i) 0) = 0 from local_cancel s z g,zero_sub]
    _ = _ := by
      apply sum_subset hv
      intro i _ hi
      simp [y,localSignal,hi]
end

section
variable (ε : ℕ → ℝ) (R : ℝ) (S : ℕ → Finset ℕ) (g : ℕ → ℕ → ℝ)

/-- Sum over the visited experts and bound their capital by the full series. -/
theorem stream_cost (hc : ∀ i, 0 < ε i) (he : Summable ε) (hr : 0 < R) (T : ℕ)
    (hb : ∀ t < T, ∀ i, |streamSlopes ε R S g i t| ≤ R) (u : ℕ → ℝ) (hu : ∀ i, 0 ≤ u i) :
    let p := streamPlay ε R S g
    (∑ t ∈ range T, ∑ i ∈ S t, u i * (localMean (S t) (g t) (p t) - g t i)) ≤
      R * (∑' i, charge (ε i) (u i) (visits S T i)) + R * ∑' i, ε i := by
  intro p
  let v := visited S T
  let z := streamStake ε R S g
  let y := streamFeed ε R S g
  calc
    _ = ∑ t ∈ range T, ∑ i ∈ v, y t i * (max (z t i) 0 - u i) := by
      apply sum_congr rfl
      intro t ht
      have hy : y t = localSignal (S t) (g t) (localPlay (S t) (z t)) := stream_read ε R S g t
      rw [hy]
      exact local_compare (S t) v (visited_sub S (mem_range.mp ht)) (z t) (g t) u
    _ ≤ R * (∑ i ∈ v, charge (ε i) (u i) (visits S T i)) + R * ∑ i ∈ v, ε i := by
      rw [sum_comm,mul_sum,mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro i _
      have h := axis_regret (ε i) R (fun t => y t i) T (hc i) hr (fun t ht => hb t ht i) (u i) (hu i)
      exact h.trans (add_le_add (mul_le_mul_of_nonneg_left
        (charge_mono (hc i) (hu i) (Nat.cast_nonneg _) (stream_clock ε R S g T i)) hr.le) le_rfl)
    _ ≤ _ := by
      rw [(visited_charge ε u S T).2]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (he.sum_le_tsum v (fun i _ => (hc i).le)) hr.le)

/-- Remark 13.16. Countably many experts, positive summable capital and arbitrary nonnegative comparator weights. -/
theorem stream_results :
  (∀ (S' : ℕ → Finset ℕ) (g' : ℕ → ℕ → ℝ) (t : ℕ),
    (∀ j < t, S j = S' j ∧ g j = g' j) →
    streamStake ε R S g t = streamStake ε R S' g' t ∧
    (S t = S' t → streamPlay ε R S g t = streamPlay ε R S' g' t)) ∧
  ((∀ i, 0 < ε i) → Summable ε → 0 < R → ∀ T : ℕ,
    (∀ t < T, (S t).Nonempty) →
    (∀ t < T, ∀ i ∈ S t, ∀ j ∈ S t, g t i - g t j ≤ R) →
    let p := streamPlay ε R S g
    let z := streamStake ε R S g
    let f := streamSlopes ε R S g
    let y := streamFeed ε R S g
    (∀ t < T, (∑ i ∈ S t, p t i) = 1 ∧ ∀ i,
      0 ≤ p t i ∧ (i ∉ S t → p t i = 0) ∧
      z t i = -(∑ j ∈ range t, f i j) / (((ticks (f i) t : ℝ)+1)*R) *
        (ε i - ∑ j ∈ range t, f i j / R * z j i) ∧
      y t i = localSignal (S t) (g t) (p t) i ∧
      f i t = raySlope (z t i) (y t i) ∧ |f i t| ≤ R ∧ (i ∉ S t → f i t = 0)) ∧
    (∀ i, (ticks (f i) T : ℝ) ≤ visits S T i) ∧
    ∀ u : ℕ → ℝ, (∀ i, 0 ≤ u i) →
      Summable (fun i => charge (ε i) (u i) (visits S T i)) ∧
      (∑ t ∈ range T, ∑ i ∈ S t, u i * (localMean (S t) (g t) (p t) - g t i)) ≤
        R * (∑' i, charge (ε i) (u i) (visits S T i)) + R * ∑' i, ε i) := by
  refine ⟨stream_past ε R S g,?_⟩
  intro hc he hr T hs h p z f y
  have hround := fun t (ht : t < T) => stream_round ε R S g t hr (hs t ht) (h t ht)
  have hb : ∀ t < T, ∀ i, |f i t| ≤ R :=
    fun t ht i => ((hround t ht).2 i).2.2.2.2.2.1
  exact ⟨hround,stream_clock ε R S g T,fun u hu =>
    ⟨(visited_charge ε u S T).1,stream_cost ε R S g hc he hr T hb u hu⟩⟩
end

end BanditRL.OnlineExperts

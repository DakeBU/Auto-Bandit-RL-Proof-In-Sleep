import BanditRLProof.RL.LinUCBRule
import BanditRLProof.RL.LinUCBScale

/-!
Agarwal et al., June 27, 2026, Section 5.2, pp. 67–70. Counterexample to the scale-uniform reading of Theorem 5.4
and Corollary 5.6. Proposition 5.8 separately assumes a lower bound on the squared radius.
-/

open MeasureTheory Matrix BanditRLProof.OFUL

noncomputable section

namespace BanditRLProof.RL.LinUCB

/-- The two allowed actions as vectors of dimension one. -/
def binary : Set (Fin 1 → ℝ) := {a | allowed (a 0)}

/-- Squared radius for Theorem 5.4 (false) or Corollary 5.6 (true), at failure level one half. -/
def schedule (pre : Bool) (s : ℝ) (t : ℕ) : ℝ :=
  s^2 * (2 + 4 * Real.log (1 + (if pre then (t:ℝ) else (t:ℝ) / s^2)) + 8 * Real.log 8)

/-- All infinite LinUCB runs on the binary instance with exact feedback. -/
def plays (pre : Bool) (s : ℝ) (x : ℕ → Fin 1 → ℝ) : Prop :=
  follows binary (s^2) (schedule pre s) x (fun i => signal (x i 0))

/-- Regret against action zero over the given prefix. -/
def cumulative (x : ℕ → Fin 1 → ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ Finset.range t, (signal 0 - signal (x i 0))

/-- Both stated bounds at unit dimension and unit parameter and action bounds. -/
def allowance (C s : ℝ) (t : ℕ) : ℝ :=
  C * s * Real.sqrt t * (Real.log (1 + (t:ℝ) / s^2) + Real.log 8)

theorem optimal_design :
  IsCompact binary ∧ binary.Nonempty ∧
  (∫ x : ℝ, x^2 ∂Measure.dirac (1:ℝ)) = 1 ∧
  (∀ μ : Measure ℝ, IsProbabilityMeasure μ → (∀ᵐ x ∂μ, allowed x) →
    (∫ x, x^2 ∂μ) ≤ 1) ∧
  (∀ a ∈ binary, (a 0)^2 ≤ 1 ∧ a 0 / Real.sqrt 1 = a 0) ∧
  Real.sqrt 1 * (-1:ℝ) = -1 := by
  have ha : ∀ x : ℝ, allowed x → x^2 ≤ 1 := by
    rintro x (rfl | rfl) <;> norm_num
  refine ⟨?_, ⟨0, Or.inl rfl⟩, ?_, ?_, ?_, ?_⟩
  · have hset : binary = {(0 : Fin 1 → ℝ), (1 : Fin 1 → ℝ)} := by
      ext x
      constructor
      · intro hx
        change x 0 = 0 ∨ x 0 = 1 at hx
        rcases hx with h|h
        · left; ext i; fin_cases i; exact h
        · right; apply Set.mem_singleton_iff.mpr; ext i; fin_cases i; exact h
      · rintro (h|h)
        · subst x; exact Or.inl rfl
        · rw [Set.mem_singleton_iff] at h
          subst x; exact Or.inr rfl
    rw [hset]
    exact (Set.finite_singleton _).insert _ |>.isCompact
  · rw [integral_dirac]; norm_num
  · intro μ hp hm
    have hu : ∀ᵐ x ∂μ, x^2 ≤ (1:ℝ) := hm.mono ha
    have hi : Integrable (fun x : ℝ => x^2) μ := by
      apply (integrable_const (1:ℝ)).mono' (by fun_prop)
      filter_upwards [hu] with x hx
      rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
    simpa using integral_mono_ae hi (integrable_const (1:ℝ)) hu
  · exact fun a h => ⟨ha _ h, by simp⟩
  · simp

theorem conditional_law :
  ∀ (a : Unit → Fin 1 → ℝ), (∀ w, a w ∈ binary) →
    ∀ (m : MeasurableSpace Unit), m ≤ (inferInstance : MeasurableSpace Unit) →
    let μ := Measure.dirac ()
    (∀ w, paid (a w 0) w ∈ Set.Icc (-1:ℝ) 1) ∧
    (∀ w, μ[fun w => paid (a w 0) w | m] w = signal (a w 0)) ∧
    ∀ u q : ℝ, 0 ≤ q → ∀ w,
      μ[fun w => Real.exp (u * (paid (a w 0) w - signal (a w 0))) | m] w ≤
        Real.exp (u^2 * q / 2) := by
  intro a ha m hm μ
  have he : (fun w => paid (a w 0) w) = fun _ : Unit => signal (a () 0) := by
    funext w; cases w; simp [paid, signal]
  refine ⟨fun w => (no_noise _ (ha w)).1 w, ?_, ?_⟩
  · intro w
    rw [he, condExp_const hm]
  · intro u q hq w
    have hz : (fun w => Real.exp (u * (paid (a w 0) w - signal (a w 0)))) =
        (fun _ : Unit => (1:ℝ)) := by
      funext j
      simp [paid, signal]
    rw [hz, condExp_const hm]
    exact Real.one_le_exp_iff.mpr (by positivity)

theorem schedule_pos (pre : Bool) (s : ℝ) (hs : 0 < s) (t : ℕ) :
    0 < schedule pre s t := by
  have hp : 0 ≤ (if pre then (t:ℝ) else (t:ℝ) / s^2) := by split <;> positivity
  have ht := Real.log_nonneg (show 1 ≤ 1 + (if pre then (t:ℝ) else (t:ℝ) / s^2) by linarith)
  have h8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  unfold schedule
  exact mul_pos (by positivity) (by linarith)

theorem initial_score (pre : Bool) (s : ℝ) (hs : 0 < s) (x : ℕ → Fin 1 → ℝ)
    (a : Fin 1 → ℝ) :
    optimisticScore (finiteHorizonRidgeEstimate (Matrix.scalar (Fin 1) (s^2))
      (fun i (_ : Unit) => x i) (fun i (_ : Unit) => signal (x i 0)) 0 ())
      (regularizedPrefixFeatureGram (s^2) x 0) (Real.sqrt (schedule pre s 0)) a =
      value s (a 0) := by
  have hi : (Matrix.scalar (Fin 1) (s^2))⁻¹ =
      Matrix.scalar (Fin 1) ((s^2)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), map_one]
  have hb : schedule pre s 0 = initial s := by simp [schedule, initial]
  rw [regularizedPrefixFeatureGram_zero, hb]
  have hzero : finiteHorizonResponseVector (fun i (_ : Unit) => x i)
      (fun i (_ : Unit) => signal (x i 0)) 0 () = 0 := by
    ext j; simp [finiteHorizonResponseVector]
  unfold optimisticScore linearValue confidenceWidth finiteHorizonRidgeEstimate
  rw [hzero, Matrix.mulVec_zero, hi]
  simp [value, Matrix.mulVec, dotProduct, Matrix.scalar_apply]

theorem first_forced (pre : Bool) (s : ℝ) (hs : 0 < s) (x : ℕ → Fin 1 → ℝ)
    (hx : plays pre s x) : x 0 0 = 1 := by
  apply ((one_choice s hs).2.1 _).mp
  refine ⟨(hx 0).1, ?_⟩
  intro y hy
  have h := (hx 0).2 (show (fun _ : Fin 1 => y) ∈ binary from hy)
  simpa only [initial_score pre s hs x] using h

theorem both_fail :
  ∀ C : ℝ, 0 < C → ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ pre : Bool,
    (∀ t, 0 < schedule pre s t) ∧ schedule pre s 0 < 1 ∧
    (∃ x, plays pre s x) ∧
    (∀ x, plays pre s x → x 0 0 = 1 ∧ cumulative x 1 = 1 ∧ allowance C s 1 < 1) ∧
    ∀ X : Unit → ℕ → Fin 1 → ℝ, (∀ w, plays pre s (X w)) →
      (Measure.dirac ()) {w | ∀ t : ℕ, 0 < t → cumulative (X w) t ≤ allowance C s t} = 0 := by
  intro C hC
  obtain ⟨s,hs,h1,hi,he,_,_⟩ := first_obstruction C hC
  refine ⟨s,hs,h1,?_⟩
  intro pre
  have hp := schedule_pos pre s hs
  have hall (x : ℕ → Fin 1 → ℝ) (hx : plays pre s x) :
      x 0 0 = 1 ∧ cumulative x 1 = 1 ∧ allowance C s 1 < 1 := by
    have ha := first_forced pre s hs x hx
    refine ⟨ha, by simp [cumulative,ha,signal], ?_⟩
    simpa [allowance,expense] using he
  refine ⟨hp, by simpa [schedule,initial] using hi, ?_, hall, ?_⟩
  · obtain ⟨hc,hn,_⟩ := optimal_design
    obtain ⟨p,hp',_⟩ := causal_policy binary hc hn (s^2) (schedule pre s)
      (by positivity) (fun t => (hp t).le)
    exact ⟨p (fun _ a => signal (a 0)),hp' _⟩
  · intro X hx
    have hempty : {w | ∀ t : ℕ, 0 < t → cumulative (X w) t ≤ allowance C s t} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro w hw
      have h := hw 1 (by decide)
      obtain ⟨_,hr,hlt⟩ := hall _ (hx w)
      rw [hr] at h
      exact (not_le.mpr hlt) h
    rw [hempty,measure_empty]

end BanditRLProof.RL.LinUCB

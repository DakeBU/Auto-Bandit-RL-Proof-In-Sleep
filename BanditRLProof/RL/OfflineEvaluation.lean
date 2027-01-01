import BanditRLProof.RL.OfflinePlanning
/-!
Agarwal et al., June 27, 2026, Algorithm 2 and 3.6 through 3.8, pp. 43-45.
Read the fitted table at the next policy action until the terminal
date, where continuation is zero. Fixed inputs and independent
successors allow the same measurable event as in offline planning.
-/

open Matrix MeasureTheory ProbabilityTheory BanditRLProof.StageControl
namespace BanditRLProof.FixedRegression
section
variable {S A : Type*} {d n : ℕ}

/-- Evaluate the linear prediction under the policy, using zero from the terminal date on. -/
noncomputable def policyRead (H : ℕ) (φ : S × A → Fin d → ℝ)
    (f : ℕ → S → A) (h : ℕ) (u : Fin d → ℝ) (y : S) : ℝ :=
  if h < H then table φ u (y,f h y) else 0

/-- All backward least squares choices with a fixed policy and variable batch sizes. -/
def evaluates {m : ℕ → ℕ} (H : ℕ) (φ : S × A → Fin d → ℝ)
    (f : ℕ → S → A) (B : ∀ h, Batch S A (m h)) (w : ℕ → Fin d → ℝ) : Prop :=
  w H = 0 ∧ ∀ h < H, IsMinOn
    (objective (φ ∘ (B h).pair)
      (fun i => (B h).reward i + policyRead H φ f (h+1) (w (h+1)) ((B h).next i)))
    Set.univ (w h)

/-- Each policy backup lies in the feature span, including the final reward. -/
def completeFor [MeasurableSpace S] [MeasurableSpace A] (M : Model S A) (H : ℕ)
    (φ : S × A → Fin d → ℝ) (f : ℕ → S → A) : Prop :=
  ∀ h < H, ∀ w, ∃ u, ∀ z, u ⬝ᵥ φ z =
    backup (M.P h) (M.r h) (policyRead H φ f (h+1) w) z

end

section
/-- Closure tests at the last decision reduce to linearity of reward. -/
theorem complete_split {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d : ℕ}
    (M : Model S A) (H : ℕ) (φ : S × A → Fin d → ℝ) (f : ℕ → S → A) :
    completeFor M H φ f ↔
      (∀ h, h+1 < H → ∀ w, ∃ u, ∀ z, u ⬝ᵥ φ z =
        backup (M.P h) (M.r h) (fun y => table φ w (y,f (h+1) y)) z) ∧
      (∀ h, h+1 = H → ∃ u, ∀ z, u ⬝ᵥ φ z = M.r h z) := by
  constructor
  · intro hc
    constructor
    · intro h hh w
      simpa only [backup, policyRead, if_pos hh] using hc h (by omega) w
    · intro h hh
      simpa [policyRead, hh, backup] using hc h (by omega) 0
  · rintro ⟨hi,hl⟩ h hh w
    by_cases ht : h+1 < H
    · simpa only [backup, policyRead, if_pos ht] using hi h ht w
    · simpa [policyRead,ht,backup] using hl h (by omega)

/-- A minimizing trajectory always exists. Full rank identifies its inverse recursion. -/
theorem lspe :
  ∀ {S A : Type*} {d : ℕ} {m : ℕ → ℕ} (H : ℕ) (φ : S × A → Fin d → ℝ)
    (f : ℕ → S → A) (B : ∀ h, Batch S A (m h)),
    (∃ w, evaluates H φ f B w) ∧
    ((∀ h < H, 0 < m h ∧ IsUnit (moment (φ ∘ (B h).pair))) →
      ∀ w, evaluates H φ f B w ↔ w H = 0 ∧ ∀ h < H,
        w h = estimate (φ ∘ (B h).pair)
          (fun i => (B h).reward i + policyRead H φ f (h+1) (w (h+1)) ((B h).next i))) := by
  intro S A d m H φ f B
  constructor
  · let F := fun h u => Classical.choose (fit_exists (φ ∘ (B h).pair)
      (fun i => (B h).reward i + policyRead H φ f (h+1) u ((B h).next i)))
    refine ⟨datedFit H F,by simp [datedFit,reverseFit],?_⟩
    intro h hh
    rw [datedFit_step H F hh]
    exact Classical.choose_spec (fit_exists _ _)
  · intro hx w
    exact and_congr_right' (forall_congr' fun h => forall_congr' fun hh =>
      fit_iff _ _ (hx h hh).1 (hx h hh).2 _)
end

section
/-- For a fixed policy the remaining error grows by at most one residual per date. -/
theorem evaluation_error :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] (M : Model S A)
    (H : ℕ) (f : ℕ → S → A) (hf : ∀ h, Measurable (f h))
    (Q : ℕ → S × A → ℝ) (V : ℕ → S → ℝ) (η : ℝ),
    0 ≤ η → (∀ h ≤ H, Measurable (V h)) → (∀ y, V H y = 0) →
    (∀ h < H, ∀ y, V h y = Q h (y,f h y)) →
    (∀ h < H, ∀ z, |Q h z - backup (M.P h) (M.r h) (V (h+1)) z| ≤ η) →
    ∀ h ≤ H, ∀ q y,
      |runV (reverseData M H) (dated H f hf) (H-h) q y - V h y| ≤ ((H-h:ℕ):ℝ)*η := by
  intro S A _ _ M H f hf Q V η _ hm hz hlink he h hh
  induction hh using Nat.decreasingInduction with
  | self => simp [runV,runQ,hz]
  | of_succ h hh ih =>
    intro p s
    have ht : h < H := by omega
    let x := (s,f h s)
    let π := dated H f hf
    have hstep : runQ (reverseData M H) π (H-h) p x =
        M.r h x + ∫ y, runV (reverseData M H) π (H-(h+1)) (push p x) y ∂M.P h x := by
      rw [show H-h = H-(h+1)+1 by omega,runQ_step]
      simp only [reverseData,show H-1-(H-(h+1)) = h by omega]
    have hi := runV_int (reverseData M H) π (H-(h+1)) (push p x) (M.P h x)
    have r := residual_step (M.P h x) (hm (h+1) hh) hi
      (fun y => (abs_sub_comm _ _).le.trans (ih (push p x) y)) (he h ht x) hstep
    have e : ((H-h:ℕ):ℝ) = ((H-(h+1):ℕ):ℝ)+1 := by
      exact_mod_cast (show H-h = H-(h+1)+1 by omega)
    rw [hlink h ht s,dated_value M H f hf h ht p s,abs_sub_comm,e,add_mul,one_mul]
    exact r

/-- Uniform value error transfers to every initial law and gives integrability of the estimate. -/
theorem evaluation_average {S : Type*} [MeasurableSpace S] {u v : S → ℝ} {ε : ℝ}
    (μ : Measure S) [IsProbabilityMeasure μ] (hm : Measurable u) (hv : Integrable v μ)
    (h : ∀ y, |v y - u y| ≤ ε) :
    Integrable u μ ∧ |(∫ y, v y ∂μ) - ∫ y, u y ∂μ| ≤ ε := by
  have hi : Integrable (fun y => v y - u y) μ :=
    Integrable.of_bound (hv.1.sub hm.aestronglyMeasurable) ε
      (Filter.Eventually.of_forall fun y => by simpa using h y)
  have hu : Integrable u μ := by
    simpa only [sub_sub_cancel] using
      (show Integrable (v - (v - u)) μ from hv.sub hi)
  have hd := norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => v y - u y)
    (C := ε) (Filter.Eventually.of_forall fun y => by simpa using h y)
  rw [integral_sub hv hu,Real.norm_eq_abs,probReal_univ,mul_one] at hd
  exact ⟨hu,hd⟩
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d n : ℕ}
    (M : Model S A) (H : ℕ) (φ : S × A → Fin d → ℝ) (f : ℕ → S → A)

/-- A fixed measurable policy reads off a jointly measurable value. -/
theorem read_measurable (hm : Measurable φ) (hf : ∀ h, Measurable (f h)) (h : ℕ) :
    Measurable (Function.uncurry (policyRead H φ f h)) := by
  change Measurable (fun z : (Fin d → ℝ) × S => policyRead H φ f h z.1 z.2)
  by_cases hh : h < H
  · simp only [policyRead,if_pos hh,table,dotProduct]
    fun_prop
  · simp only [policyRead,if_neg hh]
    exact measurable_const

/-- Evaluating a fixed policy preserves each interval containing zero. -/
theorem read_compatible (hm : Measurable φ) (hf : ∀ h, Measurable (f h))
    (hc : completeFor M H φ f) : compatible M H φ (policyRead H φ f) := by
  intro h hh
  refine ⟨read_measurable H φ f hm hf _,?_,hc h hh⟩
  intro w l b hl hb hw y
  unfold policyRead
  split
  · exact hw _
  · exact ⟨hl,hb⟩

/-- Full rank forces agreement with the common measurable recursion at each date. -/
theorem evaluation_unique (a : ℕ → Fin n → S × A)
    (hn : 0 < n) (hg : ∀ h < H, IsUnit (moment (φ ∘ a h)))
    (ω : ℕ → Fin n → S) (w : ℕ → Fin d → ℝ)
    (hw : evaluates (m := fun _ => n) H φ f (fun h => observations M (a h) ω h) w)
    (h : ℕ) (hh : h ≤ H) :
    w h = offlineAt M H φ a (policyRead H φ f) ω h := by
  have hr := ((lspe (m := fun _ => n) H φ f (fun h => observations M (a h) ω h)).2
    (fun i hi => ⟨hn,hg i hi⟩) w).mp hw
  induction hh using Nat.decreasingInduction with
  | self => simp [hr.1,offlineAt,datedFit,reverseFit]
  | of_succ h hh ih =>
    rw [hr.2 h hh,ih,offline_step M H φ a _ ω hh]
    rfl
end

section
/-- A single event works for all minimizing fits and all initial laws of this fixed policy. -/
theorem evaluation_rate :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d n : ℕ} [NeZero d]
    (M : Model S A) (H : ℕ) (φ : S × A → Fin d → ℝ)
    (f : ℕ → S → A) (hf : ∀ h, Measurable (f h))
    (D : Matrix (Fin d) (Fin d) ℝ) (κ : ℝ) (a : ℕ → Fin n → S × A)
    (seed : S) (ε δ c : ℝ),
    0 < H → Measurable φ → completeFor M H φ f →
    D.PosDef → (∀ z, φ z ⬝ᵥ (D⁻¹ *ᵥ φ z) ≤ (d:ℝ)) → covered φ D κ H a →
    0 < ε → ε < 1 → 0 < δ → δ < 1 → 32 ≤ c →
    c * κ * (H:ℝ)^4 * (d:ℝ)^2 * Real.log (H / δ) / ε^2 ≤ n →
    ∃ E, MeasurableSet E ∧ 1 - δ ≤ (dataLaw M H a seed H).real E ∧
      ∀ ω ∈ E,
        let B := fun h => observations M (a h) ω h
        (∃ w, evaluates (m := fun _ => n) H φ f B w) ∧
        ∀ w, evaluates (m := fun _ => n) H φ f B w → ∀ q : Past S A,
          let v := runV (reverseData M H) (dated H f hf) H q
          let u := policyRead H φ f 0 (w 0)
          (∀ y, |v y - u y| ≤ ε) ∧
          ∀ (μ : Measure S) [IsProbabilityMeasure μ],
            Integrable u μ ∧ |(∫ y, v y ∂μ) - ∫ y, u y ∂μ| ≤ ε := by
  intro S A _ _ d n _ M H φ f hf D κ a seed ε δ c hH hm hc hD hv ha he he' hd hd' hc' hn
  have hlog : 0 ≤ Real.log (H / δ) := Real.log_nonneg ((one_le_div hd).mpr
    (hd'.le.trans (by exact_mod_cast hH : (1:ℝ) ≤ H)))
  have hk : 0 ≤ κ := zero_le_one.trans ha.1
  have hn' : 32 * κ * (H:ℝ)^4 * (d:ℝ)^2 * Real.log (H / δ) / ε^2 ≤ n := by
    apply le_trans _ hn
    gcongr
  let V := policyRead H φ f
  have hV := read_compatible M H φ f hm hf hc
  have hG := coverage_cap φ D κ H a hD hv ha
  have hp := (offline_radius hH ha.1 he hd hd' hn').1
  obtain ⟨hE,hprob⟩ := offline_uniform M H φ D κ a V seed ε δ hH hV hD hv ha he he' hd hd' hn'
  refine ⟨_,hE,hprob,?_⟩
  intro ω hw
  refine ⟨(lspe (m := fun _ => n) H φ f (fun h => observations M (a h) ω h)).1,?_⟩
  intro w hfit q
  have hi := evaluation_unique M H φ f a hp (fun h hh => (hG h hh).1.isUnit) ω w hfit
  have hη : 0 ≤ ε/(2*H) := by positivity
  have hm' : ∀ h ≤ H, Measurable (V h (w h)) := fun h _ =>
    (read_measurable H φ f hm hf h).comp (measurable_const.prodMk measurable_id)
  have err := evaluation_error M H f hf (fun h => table φ (w h)) (fun h => V h (w h))
    _ hη hm' (by simp [V,policyRead]) (by intro h hh y; simp [V,policyRead,hh]) (by
      intro h hh z
      dsimp only
      rw [hi h hh.le,hi (h+1) hh]
      exact offline_residual M H φ a V hη hw h hh (by omega) z) 0 (by omega) q
  simp only [Nat.sub_zero] at err
  have hb : (H:ℝ) * (ε/(2*H)) ≤ ε := by
    have eq := mul_div_cancel₀ ε (by positivity : 2*(H:ℝ) ≠ 0)
    linarith
  have hpt := fun y => (err y).trans hb
  exact ⟨hpt,fun μ _ => evaluation_average μ (hm' 0 (by omega))
    (runV_int (reverseData M H) (dated H f hf) H q μ) hpt⟩
end

end BanditRLProof.FixedRegression

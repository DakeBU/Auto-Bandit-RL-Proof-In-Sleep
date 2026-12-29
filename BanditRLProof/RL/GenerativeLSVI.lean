import BanditRLProof.RL.FreshRegression
import BanditRLProof.RL.BellmanResidual
/-!
Agarwal et al., June 27, 2026, Theorem 3.2, printed pp. 39-42.
Sample fresh batches backwards. A successful suffix bounds the next
unclipped predictions and hence the next noise scale. Integrating over
that suffix loses at most one stage failure allowance. The final bound
uses a single event for every measurable greedy tie resolution.
-/

open Matrix MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped NNReal
namespace BanditRLProof.FixedRegression
section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d n : ℕ}

/-- Every optimal backup of a linear table has a linear representative. -/
def closedBackups (M : Model S A) (H : ℕ) (φ : S × A → Fin d → ℝ) : Prop :=
  ∀ h < H, ∀ w : Fin d → ℝ, ∃ u : Fin d → ℝ, ∀ z,
    u ⬝ᵥ φ z = backup (M.P h) (M.r h) (envelope (table φ w)) z

/-- Generate the last k dates by independent products in reverse order, with seed padding outside them. -/
noncomputable def batchLaw (M : Model S A) (H : ℕ) (a : Fin n → S × A) (seed : S) :
    ℕ → Measure (ℕ → Fin n → S)
  | 0 => Measure.dirac (fun _ _ => seed)
  | k+1 => ((batchLaw M H a seed k).prod (rowLaw (M.P (H-1-k)) a)).map
      (fun w => Function.update w.1 (H-1-k) w.2)

/-- Pair the successor array with the planned rows and their immediate rewards. -/
noncomputable def observations (M : Model S A) (a : Fin n → S × A)
    (ω : ℕ → Fin n → S) (h : ℕ) : Batch S A n :=
  ⟨a, M.r h ∘ a, ω h⟩

/-- Apply the inverse regression recursion to a given array of observations. -/
noncomputable def fittedAt (M : Model S A) (H : ℕ) (φ : S × A → Fin d → ℝ)
    (a : Fin n → S × A) (ω : ℕ → Fin n → S) :=
  datedFit H (fun h u => regStep φ (M.r h) a (envelope (table φ u)) (ω h))

/-- Uniform squared residual control on the last k dates. -/
def stageSuccess (M : Model S A) (H : ℕ) (φ : S × A → Fin d → ℝ)
    (a : Fin n → S × A) (η : ℝ) (k : ℕ) : Set (ℕ → Fin n → S) :=
  {ω | ∀ h < H, H ≤ h+k →
    accurate φ (M.P h) (M.r h) a
      (envelope (table φ (fittedAt M H φ a ω (h+1)))) (ω h) (η^2)}

end

section
open scoped ENNReal
/-- If each good section fails with probability at most e, the product loses at most e. -/
theorem fresh_product {T Y : Type*} [MeasurableSpace T] [MeasurableSpace Y]
    (μ : Measure T) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : Set T) (B : Set (T × Y)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (e : ℝ) (hn : 0 ≤ e)
    (hs : ∀ t ∈ A, 1 - e ≤ ν.real {y | (t,y) ∈ B}) :
    μ.real A - e ≤ (μ.prod ν).real B := by
  have hi : ENNReal.ofReal (1-e) * μ A ≤ μ.prod ν B := by
    rw [Measure.prod_apply hB, ← setLIntegral_const, ← lintegral_indicator hA]
    apply lintegral_mono
    intro t
    by_cases ht : t ∈ A
    · rw [Set.indicator_of_mem ht]
      exact (ENNReal.ofReal_le_of_le_toReal (hs t ht))
    · simp [ht]
  have hr := ENNReal.toReal_mono (measure_ne_top _ _) hi
  rw [ENNReal.toReal_mul] at hr
  apply le_trans _ hr
  have hu : μ.real A ≤ 1 := by
    simpa using (measureReal_mono (μ := μ) (Set.subset_univ A))
  have hp : 0 ≤ μ.real A := measureReal_nonneg
  change μ.real A - e ≤ _ * μ.real A
  rw [ENNReal.toReal_ofReal']
  nlinarith [mul_le_mul_of_nonneg_right (le_max_left (1-e) 0) hp]

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {n : ℕ}

/-- Replacing one date by a new batch is a measurable operation. -/
theorem write_measurable (h : ℕ) :
    Measurable fun w : (ℕ → Fin n → S) × (Fin n → S) => Function.update w.1 h w.2 := by
  apply measurable_pi_lambda
  intro i
  by_cases he : i = h
  · subst i
    simpa using (measurable_snd : Measurable (Prod.snd : (ℕ → Fin n → S) × (Fin n → S) → _))
  · simp only [Function.update_of_ne he]
    exact (measurable_pi_apply i).comp measurable_fst

/-- The reverse sampling construction gives a probability measure. -/
instance batch_probability (M : Model S A) (H : ℕ) (a : Fin n → S × A) (seed : S) (k : ℕ) :
    IsProbabilityMeasure (batchLaw M H a seed k) := by
  induction k with
  | zero => rw [batchLaw]; infer_instance
  | succ k ih =>
    rw [batchLaw]
    exact Measure.isProbabilityMeasure_map (write_measurable _).aemeasurable
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d n : ℕ}
    (M : Model S A) (H : ℕ) (φ : S × A → Fin d → ℝ) (a : Fin n → S × A)

/-- No decisions remain at the terminal date. -/
theorem fitted_terminal (ω : ℕ → Fin n → S) : fittedAt M H φ a ω H = 0 := by
  simp [fittedAt,datedFit,reverseFit]

/-- The current fitted coefficient uses the next fitted envelope. -/
theorem fitted_at_step (ω : ℕ → Fin n → S) {h : ℕ} (hh : h < H) :
    fittedAt M H φ a ω h =
      regStep φ (M.r h) a (envelope (table φ (fittedAt M H φ a ω (h+1)))) (ω h) := by
  unfold fittedAt
  rw [datedFit_step _ _ hh]

/-- A new observation cannot change a coefficient from a later date. -/
theorem update_future (ω : ℕ → Fin n → S) (h : ℕ) (y : Fin n → S)
    (i : ℕ) (hi : i ≤ H) (hlt : h < i) :
    fittedAt M H φ a (Function.update ω h y) i = fittedAt M H φ a ω i := by
  induction hi using Nat.decreasingInduction with
  | self => rw [fitted_terminal,fitted_terminal]
  | of_succ i hi ih =>
    have ht : i < H := hi
    rw [fitted_at_step _ _ _ _ _ ht, fitted_at_step M H φ a ω ht,
      Function.update_of_ne hlt.ne', ih (by omega)]

/-- A successful new fit extends the successful suffix by one date. -/
theorem stage_insert (η : ℝ) (ω : ℕ → Fin n → S) (y : Fin n → S)
    (k h : ℕ) (he : h+k+1 = H) (hw : ω ∈ stageSuccess M H φ a η k)
    (hy : accurate φ (M.P h) (M.r h) a
      (envelope (table φ (fittedAt M H φ a ω (h+1)))) y (η^2)) :
    Function.update ω h y ∈ stageSuccess M H φ a η (k+1) := by
  intro i hi hk
  rw [update_future M H φ a ω h y (i+1) hi (by omega)]
  by_cases ha : i = h
  · subst i
    rw [Function.update_self]
    exact hy
  rw [Function.update_of_ne ha]
  exact hw i hi (by omega)
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Finite A] {d n : ℕ}
    (M : Model S A) (H : ℕ) (φ : S × A → Fin d → ℝ) (a : Fin n → S × A)

/-- The finite action envelope is measurable in the coefficient and state together. -/
theorem joint_envelope (hm : Measurable φ) :
    Measurable (Function.uncurry fun w : Fin d → ℝ => envelope (table φ w)) := by
  apply Measurable.iSup (f := fun b (t : (Fin d → ℝ) × S) => t.1 ⬝ᵥ φ (t.2,b))
  intro b
  unfold dotProduct
  fun_prop

/-- The coefficients are measurable in the observed array. -/
theorem measurable_fit (hm : Measurable φ) (h : ℕ) (hh : h ≤ H) :
    Measurable fun ω => fittedAt M H φ a ω h := by
  induction hh using Nat.decreasingInduction with
  | self =>
    simp only [fitted_terminal]
    exact measurable_const
  | of_succ h hh ih =>
    simp_rw [fitted_at_step M H φ a _ (show h < H from hh)]
    have hh' : Measurable (fun ω : ℕ → Fin n → S => ω h) := measurable_pi_apply h
    have ht := measurable_update φ (M.r h) a (fun w => envelope (table φ w)) (joint_envelope φ hm)
    have hh'' := ht.comp (ih.prodMk hh')
    exact hh''

/-- The suffix success event is measurable, even for an uncountable state space. -/
theorem stage_measurable (hm : Measurable φ) (hc : closedBackups M H φ)
    (hn : 0 < n) (hg : IsUnit (moment (φ ∘ a))) (η : ℝ) (k : ℕ) :
    MeasurableSet (stageSuccess M H φ a η k) := by
  unfold stageSuccess
  simp only [Set.setOf_forall]
  refine MeasurableSet.iInter fun h => MeasurableSet.iInter fun hh =>
    MeasurableSet.iInter fun _ => ?_
  have ht := measurable_accurate φ (M.P h) (M.r h) a _ (η^2) hn hg
    (joint_envelope φ hm) (hc h hh)
  have hω : Measurable (fun ω : ℕ → Fin n → S => ω h) := measurable_pi_apply h
  have result := ((measurable_fit M H φ a hm (h+1) hh).prodMk hω) ht
  exact result
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Finite A] [Nonempty A]
    {d n : ℕ} (M : Model S A) (H : ℕ) (φ : S × A → Fin d → ℝ) (a : Fin n → S × A)

omit [Finite A] [Nonempty A] in
/-- Read the squared success event as an absolute Bellman error. -/
theorem suffix_residual {ω : ℕ → Fin n → S} {η : ℝ} (he : 0 ≤ η)
    {k : ℕ} (hw : ω ∈ stageSuccess M H φ a η k)
    (h : ℕ) (hh : h < H) (hk : H ≤ h+k) (z : S × A) :
    |table φ (fittedAt M H φ a ω h) z -
      backup (M.P h) (M.r h) (envelope (table φ (fittedAt M H φ a ω (h+1)))) z| ≤ η := by
  rw [fitted_at_step _ _ _ _ _ hh]
  exact (sq_le_sq.mp (hw h hh hk z)).trans_eq (abs_of_nonneg he)

/-- Bound the unclipped continuation directly by the number of remaining decisions. -/
theorem suffix_range (hm : Measurable φ) {ω : ℕ → Fin n → S} {η : ℝ} (he : 0 ≤ η)
    {k : ℕ} (hw : ω ∈ stageSuccess M H φ a η k)
    (h : ℕ) (hh : h ≤ H) (hk : H ≤ h+k) (y : S) :
    envelope (table φ (fittedAt M H φ a ω h)) y ∈
      Set.Icc (-((H-h:ℕ):ℝ)*η) (((H-h:ℕ):ℝ)*(1+η)) := by
  induction hh using Nat.decreasingInduction generalizing y with
  | self => simp [fitted_terminal,table,envelope]
  | of_succ h hh ih =>
    let V := envelope (table φ (fittedAt M H φ a ω (h+1)))
    have hv : Measurable V := by
      apply measurable_envelope
      unfold table dotProduct
      fun_prop
    have hb (z : S × A) : table φ (fittedAt M H φ a ω h) z ∈
        Set.Icc (-((H-h:ℕ):ℝ)*η) (((H-h:ℕ):ℝ)*(1+η)) := by
      let m : ℝ := ((H-(h+1):ℕ):ℝ)
      have bounds (x) : V x ∈ Set.Icc (-m*η) (m*(1+η)) := ih (by omega) x
      have hi : Integrable V (M.P h z) := Integrable.of_mem_Icc _ _ hv.aemeasurable
        (Filter.Eventually.of_forall bounds)
      have lo : -m*η ≤ ∫ x, V x ∂M.P h z := by
        simpa using integral_mono (integrable_const (-m*η)) hi (fun x => (bounds x).1)
      have up : (∫ x, V x ∂M.P h z) ≤ m*(1+η) := by
        simpa using integral_mono hi (integrable_const (m*(1+η))) (fun x => (bounds x).2)
      have hr := abs_le.mp (suffix_residual M H φ a he hw h hh hk z)
      unfold backup at hr
      have ht : ((H-h:ℕ):ℝ) = m + 1 := by
        rw [show H-h = H-(h+1)+1 by omega, Nat.cast_add,Nat.cast_one]
      rw [ht]
      have h1 := M.bounds h z
      constructor <;> linarith only [h1.1,h1.2,lo,up,hr.1,hr.2]
    let b := Classical.arbitrary A
    exact ⟨(hb (y,b)).1.trans (le_ciSup (Set.finite_range
      (fun c => table φ (fittedAt M H φ a ω h) (y,c))).bddAbove b),
      ciSup_le (fun c => (hb (y,c)).2)⟩

/-- A successful suffix permits a noise scale of H, or zero for a one-date problem. -/
theorem interval_suffix (hm : Measurable φ) {ω : ℕ → Fin n → S} {η : ℝ} (he : 0 ≤ η)
    (he' : η ≤ 1/2) {k : ℕ} (hw : ω ∈ stageSuccess M H φ a η k)
    (h : ℕ) (hk : h+k+1 = H) :
    ∀ y, envelope (table φ (fittedAt M H φ a ω (h+1))) y ∈
      Set.Icc (-(k:ℝ)*η) (-(k:ℝ)*η+2*(if H=1 then 0 else (H:ℝ))) := by
  intro y
  have b := suffix_range M H φ a hm he hw (h+1) (by omega) (by omega) y
  rw [show H-(h+1)=k by omega] at b
  refine ⟨b.1, b.2.trans ?_⟩
  split
  · rw [show k=0 by omega]
    simp
  · have hle : (k:ℝ) ≤ H := by exact_mod_cast (show k ≤ H by omega)
    nlinarith [mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (α := ℝ) k)]
end

section
/-- The stage budget is positive even when the log term is small. -/
theorem budget_positive {H d N : ℕ} [NeZero d] {ε δ : ℝ}
    (hH : 0 < H) (he : 0 < ε) (hd : 0 < δ) (hd' : δ < 1)
    (hN : 32 * (H:ℝ)^4 * (d:ℝ)^2 * Real.log (H / δ) / ε^2 ≤ N) :
    0 < N := by
  have hu : 0 < Real.log (H / δ) := Real.log_pos ((one_lt_div hd).mpr
    (hd'.trans_le (by exact_mod_cast hH : (1:ℝ) ≤ H)))
  have hd0 : 0 < d := NeZero.pos d
  have hp : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hN
  exact_mod_cast hp

/-- The fourth-power budget pays for squared tolerance epsilon squared over four H squared. -/
theorem budget_radius {H d N : ℕ} [NeZero d] {ε δ : ℝ}
    (hH : 0 < H) (he : 0 < ε) (hd : 0 < δ) (hd' : δ < 1)
    (hN : 32 * (H:ℝ)^4 * (d:ℝ)^2 * Real.log (H / δ) / ε^2 ≤ N) :
    (d:ℝ) * (if H = 1 then 0 else (H:ℝ))^2 *
        (Real.sqrt d + Real.sqrt (2 * Real.log (1/(δ/H))))^2 / N ≤ (ε / (2*H))^2 := by
  by_cases hh : H = 1
  · rw [if_pos hh]
    simpa using sq_nonneg (ε / (2*H))
  rw [if_neg hh,show 1 / (δ / (H:ℝ)) = H / δ by rw [one_div,inv_div]]
  have hn : (0:ℝ) < N := by exact_mod_cast budget_positive hH he hd hd' hN
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (NeZero.one_le : 1 ≤ d)
  have hH2 : (2:ℝ) ≤ H := by exact_mod_cast (show 2 ≤ H by omega)
  let u := Real.log (H / δ)
  have hu : 1/2 ≤ u := by
    have h2 : 2 ≤ (H:ℝ)/δ := (le_div_iff₀ hd).mpr (by linarith)
    have hl := Real.log_le_log (by norm_num) h2
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    unfold u
    linarith
  have hr : (Real.sqrt d + Real.sqrt (2*u))^2 ≤ 8 * d * u := by
    have hm := sq_nonneg (Real.sqrt d - Real.sqrt (2*u))
    have h1 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)
    have h2 := Real.sq_sqrt (by linarith : 0 ≤ 2*u)
    have h3 := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) d)
    have h4 := mul_le_mul_of_nonneg_right hd1 (by linarith : 0 ≤ u)
    nlinarith only [hm,h1,h2,h3,h4]
  rw [div_pow,div_le_div_iff₀ hn (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr
    (show 0 ≤ (d:ℝ) * (H:ℝ)^2 by positivity)) (sq_nonneg (2*(H:ℝ))))
  have h := (div_le_iff₀ (sq_pos_of_pos he)).mp hN
  unfold u
  convert h using 1 <;> ring
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Finite A] [Nonempty A]
    {d : ℕ} [NeZero d] (M : Model S A) (H : ℕ) (φ : S × A → Fin d → ℝ)
    (s : Finset (S × A)) (p : S × A → ℝ) (N : ℕ) (a : Fin (quota s p N) → S × A)

/-- Hold a successful suffix fixed and draw only the new independent batch. -/
theorem conditional_stage {ε δ : ℝ} (hH : 0 < H) (hm : Measurable φ)
    (hc : closedBackups M H φ) (hp : validPlan φ s p) (ha : allocations s p N a)
    (he : 0 < ε) (he' : ε < 1) (hd : 0 < δ) (hd' : δ < 1)
    (hN : 32 * (H:ℝ)^4 * (d:ℝ)^2 * Real.log (H / δ) / ε^2 ≤ N)
    (k h : ℕ) (hk : h+k+1 = H) (ω : ℕ → Fin (quota s p N) → S)
    (hw : ω ∈ stageSuccess M H φ a (ε/(2*H)) k) :
    1 - δ / H ≤ (rowLaw (M.P h) a).real
      {y | Function.update ω h y ∈ stageSuccess M H φ a (ε/(2*H)) (k+1)} := by
  have h1 : (1:ℝ) ≤ H := by exact_mod_cast hH
  have ht : h < H := by omega
  have hη : ε/(2*H) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  let σ : ℝ≥0 := if H=1 then 0 else H
  have eq : (σ:ℝ) = if H=1 then 0 else (H:ℝ) := by simp [σ,apply_ite NNReal.toReal]
  let V := envelope (table φ (fittedAt M H φ a ω (h+1)))
  have hv : Measurable V := by
    apply measurable_envelope
    unfold table dotProduct
    fun_prop
  have hb : ∀ y, V y ∈ Set.Icc (-(k:ℝ)*(ε/(2*H))) (-(k:ℝ)*(ε/(2*H))+2*σ) := by
    rw [eq]
    exact interval_suffix M H φ a hm (by positivity) hη hw h hk
  have hdH : δ/H < 1 := (div_lt_one (by positivity)).mpr (hd'.trans_le h1)
  apply (fresh_fit φ (M.P h) (M.r h) s p N a V _ σ (δ/H)
    (budget_positive hH he hd hd' hN) hp ha hv hb (hc h ht _) (by positivity) hdH).trans
  apply measureReal_mono _ (measure_ne_top _ _)
  intro y hy
  apply stage_insert M H φ a _ ω y k h hk hw
  intro z
  apply (hy z).trans
  rw [eq]
  exact budget_radius hH he hd hd' hN

/-- The same measurable event controls every date and input at the fourth-power budget. -/
theorem all_stages :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Finite A] [Nonempty A]
    {d : ℕ} [NeZero d] (M : Model S A) (H : ℕ) (φ : S × A → Fin d → ℝ)
    (s : Finset (S × A)) (p : S × A → ℝ) (N : ℕ)
    (a : Fin (quota s p N) → S × A) (seed : S) (ε δ : ℝ),
    0 < H → Measurable φ → closedBackups M H φ → validPlan φ s p →
    allocations s p N a → 0 < ε → ε < 1 → 0 < δ → δ < 1 →
    32 * (H:ℝ)^4 * (d:ℝ)^2 * Real.log (H / δ) / ε^2 ≤ N →
    let E := stageSuccess M H φ a (ε / (2*H)) H
    MeasurableSet E ∧ 1 - δ ≤ (batchLaw M H a seed H).real E := by
  intro S A _ _ _ _ d _ M H φ s p N a seed ε δ hH hm hc hp ha he he' hd hd' hN E
  have hn := budget_positive hH he hd hd' hN
  obtain ⟨hlo,_,_,hall⟩ := calibration φ s p N hn hp
  have hg := (hall a ha).2.1.isUnit
  let G := stageSuccess M H φ a (ε/(2*H))
  have hG : ∀ k, MeasurableSet (G k) :=
    stage_measurable M H φ a hm hc (hn.trans_le hlo) hg _
  have aux (k : ℕ) (hk : k ≤ H) :
      1 - k*(δ/H) ≤ (batchLaw M H a seed k).real (G k) := by
    induction k with
    | zero =>
      have hz : G 0 = Set.univ := by
        apply Set.eq_univ_of_forall
        intro ω h hh hi
        omega
      simp [hz]
    | succ k ih =>
      have hi := ih (by omega)
      let h := H-1-k
      have hx : h+k+1 = H := by unfold h; omega
      let F := fun w : (ℕ → Fin (quota s p N) → S) × (Fin (quota s p N) → S) =>
        Function.update w.1 h w.2
      have hF : Measurable F := write_measurable _
      have hprod := fresh_product (batchLaw M H a seed k) (rowLaw (M.P h) a)
        (G k) (F ⁻¹' G (k+1)) (hG k) (hF (hG _)) (δ/H) (by positivity)
        (conditional_stage M H φ s p N a hH hm hc hp ha he he' hd hd' hN k h hx)
      rw [batchLaw,Measure.real, Measure.map_apply hF (hG _)]
      apply le_trans _ hprod
      push_cast
      linarith
  refine ⟨hG H,?_⟩
  have h0 : (H:ℝ) ≠ 0 := by positivity
  simpa only [mul_div_cancel₀ _ h0] using aux H le_rfl
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d n : ℕ}
    (M : Model S A) (H : ℕ) (φ : S × A → Fin d → ℝ) (a : Fin n → S × A)

/-- All valid minimizers agree with the inverse recursion at the decision and terminal dates. -/
theorem trajectory_eq (hn : 0 < n) (hg : IsUnit (moment (φ ∘ a))) (ω : ℕ → Fin n → S)
    (w : ℕ → Fin d → ℝ)
    (hw : follows (m := fun _ => n) H φ (observations M a ω) w)
    (h : ℕ) (hh : h ≤ H) : w h = fittedAt M H φ a ω h := by
  have hr := (inverse_run (m := fun _ => n) H φ (observations M a ω)
    (fun _ _ => ⟨hn,hg⟩) w).mp hw
  induction hh using Nat.decreasingInduction with
  | self => rw [fitted_terminal, hr.1]
  | of_succ h hh ih =>
    rw [hr.2 h hh, ih, fitted_at_step M H φ a ω hh]
    rfl

/-- Integrate the pointwise greedy guarantee under any initial law. -/
theorem policy_average [Finite A] [Nonempty A] (hm : Measurable φ) {η : ℝ} (he : 0 ≤ η)
    (ω : ℕ → Fin n → S) (hw : ω ∈ stageSuccess M H φ a η H)
    (f : ℕ → S → A) (hf : ∀ h, Measurable (f h))
    (hgreedy : ∀ h < H, ∀ y b, table φ (fittedAt M H φ a ω h) (y,b) ≤
      table φ (fittedAt M H φ a ω h) (y,f h y))
    (μ : Measure S) [IsProbabilityMeasure μ] (q : Past S A) :
    (∫ y, envelope (atStage M H 0) y -
      runV (reverseData M H) (dated H f hf) H q y ∂μ) ≤ 2 * H * η := by
  let Q := fun h => table φ (fittedAt M H φ a ω h)
  have hmeas : ∀ h ≤ H, Measurable (envelope (Q h)) := by
    intro h _
    apply measurable_envelope
    unfold Q table dotProduct
    fun_prop
  have hz : ∀ z, Q H z = 0 := by simp [Q, fitted_terminal,table]
  have hr := countable_actions (reverseData M H) H
  have hres := residual_bound M H η Q he hr hmeas hz
    (fun h hh z => suffix_residual M H φ a he hw h hh (by omega) z)
  have hi : Integrable (envelope (atStage M H 0)) μ :=
    envelope_int (reverseData M H) hr (H-0) (by omega) μ
  have hj := runV_int (reverseData M H) (dated H f hf) H q μ
  simpa only [integral_const,probReal_univ,one_smul,Pi.sub_apply] using
    integral_mono (hi.sub hj) (integrable_const (2 * (H:ℝ) * η))
      (fun y => (hres.2 f hf hgreedy q y).1)
end

section
/-- A fourth-power per-date budget suffices. Include the exact rounding overhead in the total. -/
theorem efficient_lsvi :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Finite A] [Nonempty A]
    {d : ℕ} [NeZero d] (M : Model S A) (H : ℕ) (φ : S × A → Fin d → ℝ)
    (s : Finset (S × A)) (p : S × A → ℝ) (seed : S) (ε δ : ℝ) (N : ℕ),
    0 < H → Measurable φ → closedBackups M H φ → validPlan φ s p →
    0 < ε → ε < 1 → 0 < δ → δ < 1 →
    32 * (H:ℝ)^4 * (d:ℝ)^2 * Real.log (H / δ) / ε^2 ≤ N →
    (∃ a, allocations s p N a) ∧
    H * quota s p N ≤ H * (N + d*(d+1)/2) ∧
    ∀ a : Fin (quota s p N) → S × A, allocations s p N a →
    ∃ E, MeasurableSet E ∧ 1 - δ ≤ (batchLaw M H a seed H).real E ∧
      ∀ ω ∈ E,
        (∃ w, follows (m := fun _ => quota s p N) H φ (observations M a ω) w) ∧
        ∀ w, follows (m := fun _ => quota s p N) H φ (observations M a ω) w →
          (∃ f : ℕ → S → A, (∀ h, Measurable (f h)) ∧
            ∀ h < H, ∀ y b, table φ (w h) (y,b) ≤ table φ (w h) (y,f h y)) ∧
          ∀ (f : ℕ → S → A) (hf : ∀ h, Measurable (f h)),
            (∀ h < H, ∀ y b, table φ (w h) (y,b) ≤ table φ (w h) (y,f h y)) →
            ∀ (μ : Measure S) [IsProbabilityMeasure μ] (q : Past S A),
              (∫ y, envelope (atStage M H 0) y -
                runV (reverseData M H) (dated H f hf) H q y ∂μ) ≤ ε := by
  intro S A _ _ _ _ d _ M H φ s p seed ε δ N hH hm hc hp he he' hd hd' hN
  have hn := budget_positive hH he hd hd' hN
  obtain ⟨hlo,hhi,hex,hall⟩ := calibration φ s p N hn hp
  refine ⟨hex,Nat.mul_le_mul_left H hhi,?_⟩
  intro a ha
  have hg := (hall a ha).2.1.isUnit
  obtain ⟨hE,hprob⟩ := all_stages M H φ s p N a seed ε δ hH hm hc hp ha he he' hd hd' hN
  refine ⟨_,hE,hprob,?_⟩
  intro ω hw
  have hl := fitted (m := fun _ => quota s p N) H φ (observations M a ω) hm
  refine ⟨hl.1,?_⟩
  intro w hfit
  refine ⟨(hl.2 w hfit).2,?_⟩
  intro f hf ht μ _ q
  have hi := trajectory_eq M H φ a (hn.trans_le hlo) hg ω w hfit
  have hb : ∀ h < H, ∀ y b, table φ (fittedAt M H φ a ω h) (y,b) ≤
      table φ (fittedAt M H φ a ω h) (y,f h y) := by
    intro h hh
    rw [← hi h hh.le]
    exact ht h hh
  apply (policy_average M H φ a hm (by positivity : 0 ≤ ε/(2*H)) ω hw f hf hb μ q).trans
  exact le_of_eq (mul_div_cancel₀ _ (by positivity : 2*(H:ℝ) ≠ 0))

/-- Theorem 3.2 for finite nonempty actions, measurable features and a given valid design. -/
theorem generative_lsvi :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Finite A] [Nonempty A]
    {d : ℕ} [NeZero d] (M : Model S A) (H : ℕ) (φ : S × A → Fin d → ℝ)
    (s : Finset (S × A)) (p : S × A → ℝ) (seed : S) (ε δ c : ℝ),
    0 < H → Measurable φ → closedBackups M H φ → validPlan φ s p →
    0 < ε → ε < 1 → 0 < δ → δ < 1 → 32 ≤ c →
    let N := ⌈c * (H:ℝ)^6 * (d:ℝ)^2 * Real.log (H / δ) / ε^2⌉₊
    ∀ a : Fin (quota s p N) → S × A, allocations s p N a →
    ∃ E, MeasurableSet E ∧ 1 - δ ≤ (batchLaw M H a seed H).real E ∧
      ∀ ω ∈ E,
        (∃ w, follows (m := fun _ => quota s p N) H φ (observations M a ω) w) ∧
        ∀ w, follows (m := fun _ => quota s p N) H φ (observations M a ω) w →
          (∃ f : ℕ → S → A, (∀ h, Measurable (f h)) ∧
            ∀ h < H, ∀ y b, table φ (w h) (y,b) ≤ table φ (w h) (y,f h y)) ∧
          ∀ (f : ℕ → S → A) (hf : ∀ h, Measurable (f h)),
            (∀ h < H, ∀ y b, table φ (w h) (y,b) ≤ table φ (w h) (y,f h y)) →
            ∀ (μ : Measure S) [IsProbabilityMeasure μ] (q : Past S A),
              (∫ y, envelope (atStage M H 0) y -
                runV (reverseData M H) (dated H f hf) H q y ∂μ) ≤ ε := by
  intro S A _ _ _ _ d _ M H φ s p seed ε δ c hH hm hc hp he he' hd hd' hc' N
  have hlog : 0 ≤ Real.log (H / δ) := Real.log_nonneg ((one_le_div hd).mpr
    (hd'.le.trans (by exact_mod_cast hH : (1:ℝ) ≤ H)))
  have hN : 32 * (H:ℝ)^4 * (d:ℝ)^2 * Real.log (H / δ) / ε^2 ≤ N := by
    unfold N
    apply le_trans _ (Nat.le_ceil _)
    have h1 : (1:ℝ) ≤ H := by exact_mod_cast hH
    have h0 : 0 ≤ c := by linarith
    gcongr <;> norm_num
    omega
  exact (efficient_lsvi M H φ s p seed ε δ N hH hm hc hp he he' hd hd' hN).2.2
end

end BanditRLProof.FixedRegression

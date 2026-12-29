import BanditRLProof.RL.StageSelection
import BanditRLProof.RL.GenerativeSampling

/-!
Agarwal et al., June 27, 2026, Theorem 2.8, pp. 27–28.
With fresh empirical rows for every stage, a risky action with no observed
failures can be selected separately at each date. Even a stationary true
kernel gives a counterexample. No lower bound for other estimators follows.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL Finset
noncomputable section
namespace BanditRLProof.StageControl

/-- One safe action at index zero and N risky alternatives. -/
abbrev Move (N : ℕ) := Fin (N+1)
/-- A separate table row for each remaining time, state and action. -/
abbrev Cell (N : ℕ) := Fin (8*N+1) × (Bool × Move N)
/-- All observations of a stage-dependent empirical model. -/
abbrev Sample (N : ℕ) := Cell N → Fin N → Bool

/-- Fit the observed stages separately. Values through the horizon do not use the fallback kernel. -/
def plugin {N : ℕ} [NeZero N] (M : Model Bool (Move N)) (ω : Sample N) :
    Model Bool (Move N) where
  P k := if h : k < 8*N+1 then
    sampledKernel (fun x i (_ : Unit) => ω (⟨k,h⟩,x) i) () else M.P k
  prob k := by split <;> infer_instance
  r := M.r
  meas := M.meas
  bounds := M.bounds

/-- At risk one quarter the two stated bounds fail at the same forced pair with probability at least three quarters. -/
def horizonWitness (c : ℝ) (N : ℕ) [NeZero N] : Prop :=
  let H := 8*N+1
  let L := Real.log (c * Fintype.card Bool * Fintype.card (Move N) / (1/4))
  let R := c*H*Real.sqrt (L/N) + c*H*L/N
  0 < L ∧ ∃ M : Model Bool (Move N),
    let μ := Measure.pi (fun j : Cell N => Measure.pi (fun _ : Fin N => M.P j.1.val j.2))
    ∃ E : Set (Sample N), MeasurableSet E ∧ 3/4 ≤ μ.real E ∧ ∀ ω ∈ E,
      let K := plugin M ω
      let x : Bool × Move N := (true,0)
      R < bell K H x - bell M H x ∧
      ∃ f : ℕ → Bool → Move N,
        let π := byState f (fun k => measurable_of_countable (f k))
        (∀ n ≤ H, ∀ h s, runV K π n h s = envelope (bell K n) s) ∧
        (∀ n ≤ H, ∀ h y, runQ K π n h y = bell K n y) ∧
        ∀ h, R < bell M H x - runQ M π H h x

namespace Hazard

variable {N : ℕ} [NeZero N]

/-- A live risky action fails on one of 2N equiprobable outcomes. -/
def risk (N : ℕ) [NeZero N] : Measure Bool :=
  empiricalRow (fun i : Fin (2*N) => decide (i ≠ 0))

instance : IsProbabilityMeasure (risk N) := by unfold risk; infer_instance

/-- The dead state is absorbing. The safe action preserves the live state. -/
def row : Bool × Move N → Measure Bool
  | (false,_) => Measure.dirac false
  | (true,a) => if a = 0 then Measure.dirac true else risk N

/-- Receive half a unit for safety or one unit for taking a risk while alive. -/
def game (N : ℕ) [NeZero N] : Model Bool (Move N) where
  P _ := ⟨row,measurable_of_countable _⟩
  prob _ := by
    constructor
    rintro ⟨s,a⟩
    change IsProbabilityMeasure (row (s,a))
    cases s
    · unfold row; infer_instance
    · unfold row; split <;> infer_instance
  r _ x := if x.1 then (if x.2 = 0 then 1/2 else 1) else 0
  meas _ := measurable_of_countable _
  bounds _ x := by split_ifs <;> norm_num

/-- Exact expectation under the risky transition. -/
theorem risk_avg (f : Bool → ℝ) :
    (∫ s, f s ∂risk N) = f true + (f false - f true) / (2*N) := by
  unfold risk
  rw [row_average]
  have h (i : Fin (2*N)) : f (decide (i ≠ 0)) =
      f true + if i = 0 then f false - f true else 0 := by
    by_cases hi : i = 0 <;> simp [hi]
  simp only [h,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq',mem_univ,if_true,Nat.cast_mul,Nat.cast_ofNat]
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  field_simp

/-- Read the true transition at a given stage. -/
theorem true_law (k : ℕ) (s : Bool) (a : Move N) :
    (game N).P k (s,a) = row (s,a) := rfl

/-- One Bellman update at the live state. -/
theorem game_step (k : ℕ) (a : Move N) :
    let v := envelope (bell (game N) k)
    bell (game N) (k+1) (true,a) =
      if a = 0 then 1/2 + v true else 1 + (v true + (v false - v true)/(2*N)) := by
  intro v
  rw [bell,true_law]
  change (if a = 0 then (1:ℝ)/2 else 1) + (∫ s, v s ∂row (true,a)) = _
  by_cases ha : a = 0
  · simp [row,ha,integral_dirac]
  · simp [row,ha,risk_avg]

/-- No continuation can earn reward from the absorbing state. -/
theorem dead_value (k : ℕ) : envelope (bell (game N) k) false = 0 := by
  induction k with
  | zero => simp [envelope,bell]
  | succ k ih =>
    have h (a : Move N) : bell (game N) (k+1) (false,a) = 0 := by
      rw [bell,true_law,row,integral_dirac,ih]
      simp [game]
    simp [envelope,h]

/-- Safety yields half the remaining horizon. Optimal play gains at most N more. -/
theorem live_bounds (k : ℕ) :
    (k:ℝ)/2 ≤ envelope (bell (game N) k) true ∧
    envelope (bell (game N) k) true ≤ (k:ℝ)/2 + N := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  induction k with
  | zero => simp [envelope,bell]
  | succ k ih =>
    constructor
    · apply le_trans _ (le_ciSup (Set.finite_range
        (fun a => bell (game N) (k+1) (true,a))).bddAbove (0 : Move N))
      rw [game_step,if_pos rfl,Nat.cast_succ]
      linarith only [ih.1]
    · apply ciSup_le
      intro a
      rw [game_step,dead_value,Nat.cast_succ]
      split
      · linarith only [ih.2]
      · have hp : 0 < (N:ℝ) := by linarith
        have e := mul_le_mul_of_nonneg_left ih.2 (show 0 ≤ (2:ℝ)*N-1 by linarith)
        field_simp
        linarith only [e, Nat.cast_nonneg (α := ℝ) k]

/-- Play the specified action for each remaining horizon regardless of the state. -/
abbrev route (f : ℕ → Move N) :=
  byState (fun k (_ : Bool) => f k) (fun _ => measurable_const)

/-- Unfold the value of one step of this route. -/
theorem route_step (f : ℕ → Move N) (k : ℕ) (h : Past Bool (Move N)) (s : Bool) :
    runV (game N) (route f) (k+1) h s =
      (game N).r k (s,f k) +
      ∫ t, runV (game N) (route f) k (push h (s,f k)) t ∂row (s,f k) := by
  rw [runV]
  simp only [Nat.add_sub_cancel,route,byState,Kernel.deterministic_apply,integral_dirac]
  rw [runQ,true_law]
  rfl

/-- A route taking only risks has total value at most 2N. -/
theorem route_bounds (f : ℕ → Move N) (hf : ∀ k, f k ≠ 0) (k : ℕ) (h : Past Bool (Move N)) :
    runV (game N) (route f) k h false = 0 ∧
    runV (game N) (route f) k h true ≤ 2*N := by
  induction k generalizing h with
  | zero => simp [runV,runQ]
  | succ k ih =>
    constructor
    · rw [route_step,row,integral_dirac,(ih _).1]
      simp [game]
    · rw [route_step,row,if_neg (hf k),risk_avg,(ih _).1]
      have a : (game N).r k (true,f k) = 1 := by simp [game,hf]
      rw [a]
      have hn : 1 ≤ (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
      have hp : 0 < (N:ℝ) := by linarith
      have e := mul_le_mul_of_nonneg_left (ih (push h (true,f k))).2
        (show 0 ≤ (2:ℝ)*N-1 by linarith)
      field_simp
      linarith only [e]

/-- Forcing safety initially still leaves a gap of at least 2N under the true dynamics. -/
theorem route_loss (f : ℕ → Move N) (hf : ∀ k, f k ≠ 0) (h : Past Bool (Move N)) :
    2*(N:ℝ) ≤ bell (game N) (8*N+1) (true,0) -
      runQ (game N) (route f) (8*N+1) h (true,0) := by
  rw [game_step,if_pos rfl,runQ,true_law,row,if_pos rfl,integral_dirac]
  change _ ≤ _ - (1/2 + runV (game N) (route f) (8*N) (push h (true,0)) true)
  have e := (live_bounds (N := N) (8*N)).1
  push_cast at e
  linarith only [e,(route_bounds f hf (8*N) (push h (true,0))).2]

/-- All rows with deterministic transitions reproduce them exactly. -/
def accurate (ω : Sample N) : Prop :=
  ∀ k : Fin (8*N+1), ∀ s a, s = false ∨ a = 0 → ω (k,s,a) = fun _ => s

/-- Every selected live row has only successes in its observed block. -/
def lucky (ω : Sample N) (f : ℕ → Move N) : Prop :=
  ∀ k : Fin (8*N+1), ω (k,true,f k.val) = fun _ => true

/-- When all successors equal the current state, the empirical update is deterministic. -/
theorem seen (ω : Sample N) (k : ℕ) (hk : k < 8*N+1) (s : Bool) (a : Move N)
    (h : ω (⟨k,hk⟩,s,a) = fun _ => s) :
    let K := plugin (game N) ω
    bell K (k+1) (s,a) = (game N).r k (s,a) + envelope (bell K k) s := by
  intro K
  have e : K.P k (s,a) = empiricalRow (fun _ : Fin N => s) := by
    unfold K plugin
    dsimp only
    rw [dif_pos hk]
    change empiricalRow (ω (⟨k,hk⟩,s,a)) = _
    rw [h]
  rw [bell,e,row_average,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [mul_div_cancel_left₀ _ hn.ne']
  rfl

/-- The fitted optimal value attains the entire remaining horizon while live. -/
theorem fitted_live (ω : Sample N) (f : ℕ → Move N) (hf : ∀ k, f k ≠ 0) (hl : lucky ω f)
    (k : ℕ) (hk : k ≤ 8*N+1) :
    envelope (bell (plugin (game N) ω) k) true = (k:ℝ) := by
  let K := plugin (game N) ω
  have reg := countable_actions K (8*N+1)
  induction k with
  | zero => simp [envelope,bell]
  | succ k ih =>
    apply le_antisymm (ciSup_le (fun a => (bell_bounds K reg (k+1) hk (true,a)).2))
    apply le_trans _ (le_ciSup (Set.finite_range
      (fun a => bell K (k+1) (true,a))).bddAbove (f k))
    unfold K
    rw [seen ω k hk true (f k) (hl ⟨k,hk⟩),ih (by omega),Nat.cast_succ]
    simp [game,hf,add_comm]

/-- The selected actions attain the empirical optimum at every state and every forced pair. -/
theorem greedy (ω : Sample N) (f : ℕ → Move N) (hf : ∀ k, f k ≠ 0)
    (hs : accurate ω) (hl : lucky ω f) :
    let K := plugin (game N) ω
    ∀ n ≤ 8*N+1, ∀ h,
      (∀ s, runV K (route f) n h s = envelope (bell K n) s) ∧
      (∀ x, runQ K (route f) n h x = bell K n x) := by
  intro K
  have hr := countable_actions K (8*N+1)
  apply (finite_optimum K (8*N+1) inferInstance (by omega) hr).2.2.2.2
    (fun k (_ : Bool) => f k) (fun _ => measurable_const)
  intro k hk s a
  unfold K
  cases s with
  | false =>
    rw [seen ω k hk false a (hs ⟨k,hk⟩ false a (Or.inl rfl)),
        seen ω k hk false (f k) (hs ⟨k,hk⟩ false (f k) (Or.inl rfl))]
    simp [game]
  | true =>
    apply (bell_bounds K hr _ hk (true,a)).2.trans
    rw [seen ω k hk true (f k) (hl ⟨k,hk⟩),fitted_live ω f hf hl k hk.le,Nat.cast_succ]
    simp [game,hf,add_comm]

/-- The fitted optimum exceeds the true optimum even with a safe initial action. -/
theorem table_gap (ω : Sample N) (f : ℕ → Move N) (hf : ∀ k, f k ≠ 0)
    (hs : accurate ω) (hl : lucky ω f) :
    2*(N:ℝ) ≤ bell (plugin (game N) ω) (8*N+1) (true,0) - bell (game N) (8*N+1) (true,0) := by
  rw [seen ω (8*N) (by omega) true 0 (hs ⟨8*N,by omega⟩ true 0 (Or.inr rfl)),
    fitted_live ω f hf hl (8*N) (by omega),game_step,if_pos rfl]
  have a : (game N).r (8*N) (true,0) = 1/2 := by simp [game]
  rw [a]
  have e := (live_bounds (N := N) (8*N)).2
  push_cast at e ⊢
  linarith only [e,Nat.cast_nonneg (α := ℝ) N]

/-- Independent samples at one stage and one state-action pair. -/
def block (j : Cell N) : Measure (Fin N → Bool) :=
  Measure.pi (fun _ : Fin N => (game N).P j.1.val j.2)

instance (j : Cell N) : IsProbabilityMeasure (block j) := by unfold block; infer_instance

/-- The independent simulator calls across all stages and rows. -/
def law (N : ℕ) [NeZero N] : Measure (Sample N) := Measure.pi block
instance : IsProbabilityMeasure (law N) := by unfold law; infer_instance

/-- True probability of remaining live after one risky action. -/
theorem live_prob : (risk N).real {true} = 1 - 1/(2*N) := by
  have h := risk_avg (N := N) (Set.indicator {true} (1 : Bool → ℝ))
  rw [integral_indicator_one (measurableSet_singleton _)] at h
  simpa [Set.indicator,sub_eq_add_neg,neg_div] using h

/-- The probability of observing no failure in one risky block is at least one half. -/
theorem block_prob (k : Fin (8*N+1)) (a : Fin N) :
    (1:ℝ)/2 ≤ (block (k,true,a.succ)).real {fun _ => true} := by
  have ha : a.succ ≠ (0 : Move N) := Fin.succ_ne_zero a
  rw [Measure.real,block,Measure.pi_singleton]
  simp only [true_law,row,if_neg ha,prod_const,card_univ,Fintype.card_fin,ENNReal.toReal_pow]
  change 1/2 ≤ ((risk N).real {true})^N
  rw [live_prob,sub_eq_add_neg]
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hp : 0 < (N:ℝ) := by linarith
  have hd : -(2:ℝ) ≤ -(1/(2*N:ℝ)) := by
    field_simp
    linarith
  apply le_trans _ (one_add_mul_le_pow hd N)
  field_simp
  linarith

/-- Every risky action has at least one observed failure at this stage. -/
def miss (k : Fin (8*N+1)) : Set (Sample N) :=
  {ω | ∀ a : Fin N, ω (k,true,a.succ) ≠ fun _ => true}

/-- Independence across actions makes a miss exponentially unlikely. -/
theorem stage_prob (k : Fin (8*N+1)) :
    (law N).real (miss k) ≤ (1/2)^N := by
  let j (a : Fin N) : Cell N := (k,true,a.succ)
  let B : Set (Fin N → Bool) := {fun _ => true}ᶜ
  have hi : Function.Injective j := by
    intro a b h
    exact Fin.succ_injective _ (congrArg (fun y => y.2.2) h)
  have eq : miss k = (↑(univ.image j) : Set (Cell N)).pi (fun _ => B) := by
    ext ω
    simp [Set.mem_pi,miss,B,j]
  rw [eq,Measure.real,law,Measure.pi_pi_finset,prod_image hi.injOn,ENNReal.toReal_prod]
  apply le_trans (b := ∏ _ : Fin N, (1/2:ℝ))
  · apply prod_le_prod (fun _ _ => ENNReal.toReal_nonneg)
    intro a _
    have e := probReal_add_probReal_compl (μ := block (j a))
      (measurableSet_singleton (fun _ : Fin N => true))
    change (block (j a)).real B ≤ 1/2
    have t : 1/2 ≤ (block (j a)).real {fun _ => true} := block_prob k a
    unfold B
    linarith only [e,t]
  · rw [prod_const,card_univ,Fintype.card_fin]

/-- The simulated deterministic rows are correct almost surely. -/
theorem accurate_ae : ∀ᵐ ω ∂law N, accurate ω := by
  unfold accurate
  refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun s => ae_all_iff.mpr fun a => ?_
  by_cases hd : s = false ∨ a = 0
  · let j : Cell N := (k,s,a)
    have hp : (game N).P j.1.val j.2 = Measure.dirac s := by
      change row (s,a) = _
      cases s
      · rfl
      · simp only [Bool.true_eq_false,false_or] at hd
        simp [row,hd]
    have h : ∀ᵐ w ∂block j, w = fun _ => s := by
      have hc (i : Fin N) : ∀ᵐ w ∂block j, w i = s := by
        have hs : ∀ᵐ y ∂(game N).P j.1.val j.2, y = s := by
          rw [hp,ae_dirac_eq]
          simp
        exact (measurePreserving_eval (fun _ : Fin N =>
          (game N).P j.1.val j.2) i).quasiMeasurePreserving.ae hs
      filter_upwards [ae_all_iff.mpr hc] with w hw using funext hw
    filter_upwards [(measurePreserving_eval block j).quasiMeasurePreserving.ae h]
      with ω hw using fun _ => hw
  · exact Filter.Eventually.of_forall fun _ e => (hd e).elim

/-- Except on a small event, one can pick an apparently safe risky action at every stage. -/
theorem success (hp : ((8*N+1:ℕ):ℝ) * (1/2)^N ≤ 1/4) :
    ∃ E : Set (Sample N), MeasurableSet E ∧ 3/4 ≤ (law N).real E ∧ ∀ ω ∈ E,
      accurate ω ∧ ∃ f : ℕ → Move N, (∀ k, f k ≠ 0) ∧ lucky ω f := by
  let bad := ⋃ k : Fin (8*N+1), miss (N := N) k
  have mb : MeasurableSet bad := (Set.to_countable _).measurableSet
  have pb : (law N).real bad ≤ 1/4 := by
    have h := (measureReal_iUnion_fintype_le (μ := law N) (miss (N := N))).trans
      (sum_le_sum (fun k _ => stage_prob k))
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    exact h.trans hp
  refine ⟨badᶜ ∩ {ω | accurate ω},(Set.to_countable _).measurableSet,?_,?_⟩
  · have e : (badᶜ ∩ {ω | accurate ω} : Set (Sample N)) =ᵐ[law N] badᶜ := by
      filter_upwards [accurate_ae] with ω h
      exact propext ⟨fun h' => h'.1,fun h' => ⟨h',h⟩⟩
    rw [Measure.real,measure_congr e]
    change 3/4 ≤ (law N).real badᶜ
    linarith only [pb,probReal_add_probReal_compl (μ := law N) mb]
  · rintro ω ⟨hw,ha⟩
    have h (k : Fin (8*N+1)) : ∃ a : Fin N, ω (k,true,a.succ) = fun _ => true := by
      by_contra! h
      exact hw (Set.mem_iUnion.mpr ⟨k,h⟩)
    choose a h using h
    let f (k : ℕ) := (a (if hk : k < 8*N+1 then ⟨k,hk⟩ else 0)).succ
    refine ⟨ha,f,fun _ => Fin.succ_ne_zero _,?_⟩
    intro k
    simpa only [f,dif_pos k.isLt,Fin.eta] using h k

open Filter Topology

/-- The displayed error radius is sublinear in N for every fixed positive constant. -/
theorem choose_size (c : ℝ) (hc : 0 < c) :
    ∃ n : ℕ, 0 < n ∧
      let L := Real.log (c * Fintype.card Bool * Fintype.card (Move n) / (1/4))
      0 < L ∧ ((8*n+1:ℕ):ℝ) * (1/2)^n ≤ 1/4 ∧
      c*((8*n+1:ℕ):ℝ)*Real.sqrt (L/n) + c*((8*n+1:ℕ):ℝ)*L/n < 2*n := by
  let g (n : ℕ) := 8*c*((n:ℝ)+1)
  have hg : Tendsto g atTop atTop := by
    unfold g
    apply Tendsto.const_mul_atTop (by positivity)
    exact tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
      tendsto_natCast_atTop_atTop
  have h := (Real.tendsto_pow_log_div_mul_add_atTop (1/(8*c)) (-1) 1 (by positivity)).comp hg
  have hz : Tendsto (fun n : ℕ => Real.log (g n) / n) atTop (𝓝 0) := by
    refine h.congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply,pow_one]
    rw [show 1/(8*c) * g n + -1 = n by unfold g; field_simp; ring]
  have hr : Tendsto (fun n : ℕ => 9*c*Real.sqrt (Real.log (g n)/n) +
      9*c*(Real.log (g n)/n)) atTop (𝓝 0) := by
    simpa using ((hz.sqrt.const_mul (9*c)).add (hz.const_mul (9*c)))
  have hp : Tendsto (fun n : ℕ => 9*((n:ℝ)*(1/2)^n)) atTop (𝓝 0) := by
    simpa using (tendsto_self_mul_const_pow_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul 9
  obtain ⟨n,hn,hg',hp',hr'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((hg.eventually (eventually_gt_atTop 1)).and
      ((hp.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))).and
        (hr.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<2)))))).exists
  refine ⟨n,hn,?_⟩
  have eq : c * Fintype.card Bool * Fintype.card (Move n) / (1/4) = g n := by
    simp [Move,g]
    ring
  rw [eq]
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hlog := Real.log_pos hg'
  have hx : ((8*n+1:ℕ):ℝ) ≤ 9*n := by push_cast; linarith
  refine ⟨hlog,?_,?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right hx (by positivity)) ?_
    rw [mul_assoc]
    exact hp'.le
  · change c*_ * Real.sqrt (Real.log (g n)/n) + c*_ * Real.log (g n)/n < _
    rw [mul_div_assoc]
    refine lt_of_le_of_lt (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hc.le) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hc.le) (by positivity))) ?_
    convert mul_lt_mul_of_pos_right hr' (show (0:ℝ)<n by linarith) using 1
    ring

end Hazard

open Hazard

variable {N : ℕ} [NeZero N]

/-- Combine the two deterministic gaps on the same sample event. -/
theorem witness_of_size (c : ℝ)
    (h : let L := Real.log (c * Fintype.card Bool * Fintype.card (Move N) / (1/4))
         0 < L ∧ ((8*N+1:ℕ):ℝ) * (1/2)^N ≤ 1/4 ∧
         c*((8*N+1:ℕ):ℝ)*Real.sqrt (L/N) + c*((8*N+1:ℕ):ℝ)*L/N < 2*N) :
    horizonWitness c N := by
  obtain ⟨hl,hp,hr⟩ := h
  obtain ⟨E,he,pe,b⟩ := success hp
  refine ⟨hl,game N,E,he,pe,?_⟩
  intro ω hw
  obtain ⟨hs,f,hf,hh⟩ := b ω hw
  have a := greedy ω f hf hs hh
  exact ⟨hr.trans_le (table_gap ω f hf hs hh),fun k _ => f k,
    fun n hn h => (a n hn h).1,fun n hn h => (a n hn h).2,
    fun h => hr.trans_le (route_loss f hf h)⟩

/-- Theorem 2.8 fails for the stagewise plug-in estimator. The policy witness is an exact empirical optimizer. -/
theorem horizon_results :
  ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∃ _ : NeZero N, horizonWitness c N := by
  intro c hc
  obtain ⟨n,hn,h⟩ := choose_size c hc
  letI : NeZero n := ⟨hn.ne'⟩
  exact ⟨n,inferInstance,witness_of_size c h⟩

end BanditRLProof.StageControl

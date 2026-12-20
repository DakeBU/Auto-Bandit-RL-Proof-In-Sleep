import BanditRLProof.OnlineKTAdvice

/-!
Orabona v10, pp. 221–222, (13.8)–(13.9). A positive shift
controls the wealth floor. Taking the shift to be T/4 requires
a known horizon. The real KL estimate uses a supported comparator.
-/

open Finset BanditRL.OnlineLearning BanditRL.OnlineEntropy.KLBoundary BanditRL.OnlineKT
noncomputable section
namespace BanditRL.OnlineExperts
variable (a : ℝ) (c : ℕ → ℝ)

def fraction (t : ℕ) : ℝ := ktPrefix c t / (2 * ((t:ℝ)+1+a))

def growth (T : ℕ) : ℝ := ∏ t ∈ range T, (1 + c t * fraction a c t)

def paceFloor (T : ℕ) (z : ℝ) := z^2 / (4 * ((T:ℝ)+a)) - (T:ℝ) / (4*a)

def paced : Bettor := fun w t past =>
  let y := fun j => if hj : j < t then past ⟨j,hj⟩ else 0
  fraction a y t * (w * growth a y t)

theorem log_tangent (x : ℝ) (hx : |x| ≤ 1/2) :
    x - x^2 ≤ Real.log (1+x) := by
  let F := fun z : ℝ => Real.log (1+z) - (z - z^2)
  let D := fun z : ℝ => z * (1+2*z) / (1+z)
  have deriv (z : ℝ) (hz : -(1/2:ℝ) ≤ z) : HasDerivAt F (D z) z := by
    have hp : 0 < 1+z := by linarith
    have h := ((hasDerivAt_id' z).const_add 1).log hp.ne'
    convert h.sub ((hasDerivAt_id' z).sub ((hasDerivAt_id' z).pow 2)) using 1
    dsimp [D]
    field_simp
    ring
  have hz : F 0 = 0 := by simp [F]
  apply sub_nonneg.mp
  change 0 ≤ F x
  rw [← hz]
  rcases le_total x 0 with h|h
  · have hm : AntitoneOn F (Set.Icc (-(1/2:ℝ)) 0) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := D) (convex_Icc _ _)
      · exact fun z he => (deriv z he.1).continuousAt.continuousWithinAt
      · exact fun z he => (deriv z (interior_subset he).1).hasDerivWithinAt
      · intro z he
        obtain ⟨lo,hi⟩ := interior_subset he
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hi (by linarith)) (by linarith)
    exact hm ⟨(abs_le.mp hx).1,h⟩ ⟨by norm_num,le_rfl⟩ h
  · have hm : MonotoneOn F (Set.Ici (0:ℝ)) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := D) (convex_Ici _)
      · intro z he
        exact (deriv z (le_trans (by norm_num) he)).continuousAt.continuousWithinAt
      · intro z he
        exact (deriv z (le_trans (by norm_num) (interior_subset he))).hasDerivWithinAt
      · intro z he
        have : 0 ≤ z := interior_subset he
        unfold D
        positivity
    exact hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h

/-- Equation (13.8) for arbitrary signed fractions of magnitude at most one half. -/
theorem log_path {T : ℕ} (hc : ∀ t < T, |c t| ≤ 1)
    (b : ℕ → ℝ) (hb : ∀ t < T, |b t| ≤ 1/2) :
    let y := ∑ t ∈ range T, c t * b t
    y - (∑ t ∈ range T, b t ^ 2) ≤ y - (∑ t ∈ range T, c t ^ 2 * b t ^ 2) ∧
    y - (∑ t ∈ range T, c t ^ 2 * b t ^ 2) ≤ ∑ t ∈ range T, Real.log (1+c t*b t) := by
  intro y
  constructor
  · apply sub_le_sub_left
    refine sum_le_sum fun t ht => ?_
    have h := abs_le.mp (hc t (mem_range.mp ht))
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [h.1,h.2])
  · unfold y
    rw [← sum_sub_distrib]
    refine sum_le_sum fun t ht => ?_
    rw [← mul_pow]
    apply log_tangent
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc t (mem_range.mp ht))).trans
      (hb t (mem_range.mp ht))

theorem half_range (ha : 0 < a) {T : ℕ} (hc : ∀ t < T, |c t| ≤ 1)
    (t : ℕ) (ht : t ≤ T) : |fraction a c t| ≤ 1/2 := by
  have hp : |ktPrefix c t| ≤ (t:ℝ) := by
    calc
      _ ≤ ∑ i ∈ range t, |c i| := abs_sum_le_sum_abs c (range t)
      _ ≤ ∑ _i ∈ range t, (1:ℝ) :=
        sum_le_sum fun i hi => hc i (lt_of_lt_of_le (mem_range.mp hi) ht)
      _ = _ := by simp
  rw [fraction,abs_div,abs_of_pos (by positivity : 0 < 2*((t:ℝ)+1+a))]
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

/-- The unconstrained quadratic minimum. The half_range lemma gives feasibility. -/
theorem fraction_min (ha : 0 < a) (t : ℕ) (u : ℝ) :
    ((t:ℝ)+1+a) * fraction a c t ^ 2 - ktPrefix c t * fraction a c t ≤
    ((t:ℝ)+1+a) * u ^ 2 - ktPrefix c t * u := by
  have h : 0 < (t:ℝ)+1+a := by positivity
  have he : 2 * ((t:ℝ)+1+a) * fraction a c t = ktPrefix c t := by
    rw [fraction,mul_div_cancel₀ _ (by positivity)]
  rw [← he]
  nlinarith only [mul_nonneg h.le (sq_nonneg (u - fraction a c t))]

def energy (t : ℕ) := ktPrefix c t ^ 2 / (4*((t:ℝ)+a))

/-- The gap in this one-step inequality is the squared fraction divided by t + a. -/
theorem energy_step (ha : 0 < a) (t : ℕ) :
    energy a c (t+1) - energy a c t ≤
      c t * fraction a c t - fraction a c t ^ 2 + c t ^ 2 / (4*((t:ℝ)+1+a)) := by
  have hp : 0 < (t:ℝ)+a := by positivity
  have hq : 0 < (t:ℝ)+1+a := by positivity
  apply sub_nonneg.mp
  convert (div_nonneg (sq_nonneg (fraction a c t)) hp.le) using 1
  simp only [energy,fraction,ktPrefix_succ,Nat.cast_succ]
  field_simp
  ring

theorem energy_sum (ha : 0 < a) (T : ℕ) :
    energy a c T ≤ (∑ t ∈ range T, c t * fraction a c t) -
      (∑ t ∈ range T, fraction a c t ^ 2) + ∑ t ∈ range T, c t^2 / (4*((t:ℝ)+1+a)) := by
  have h := sum_le_sum (s := range T) (fun i _ => energy_step a c ha i)
  rw [sum_range_sub,sum_add_distrib,sum_sub_distrib] at h
  simpa [energy,ktPrefix] using h

/-- The first fraction vanishes, so the negative correction starts at round two. -/
theorem ftrl_estimate (ha : 0 < a) {T : ℕ} (ht : 1 ≤ T) (u : ℝ) :
    (∑ t ∈ range T, -c t * (fraction a c t - u)) ≤
      ((T:ℝ)+a) * u^2 + (∑ t ∈ range T, c t^2 / (4*((t:ℝ)+1+a))) -
      ∑ t ∈ range (T-1), fraction a c (t+1)^2 := by
  have hp : 0 < (T:ℝ)+a := by positivity
  have lower : ktPrefix c T * u - ((T:ℝ)+a)*u^2 ≤ energy a c T := by
    rw [energy,le_div_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (ktPrefix c T - 2*((T:ℝ)+a)*u)]
  have hz : ∑ t ∈ range T, fraction a c t ^ 2 =
      ∑ t ∈ range (T-1), fraction a c (t+1)^2 := by
    cases T with
    | zero => omega
    | succ n =>
      rw [sum_range_succ']
      simp [fraction,ktPrefix]
  have h := lower.trans (energy_sum a c ha T)
  rw [hz,ktPrefix,Finset.sum_mul] at h
  simp only [neg_mul,mul_sub,sum_neg_distrib,sum_sub_distrib]
  linarith

theorem pace_log (ha : 0 < a) {T : ℕ} (hc : ∀ t < T, |c t| ≤ 1) :
    paceFloor a T (ktPrefix c T) ≤ ∑ t ∈ range T, Real.log (1+c t*fraction a c t) := by
  have h := log_path c hc (fraction a c) (fun t ht => half_range a c ha hc t ht.le)
  have err : (∑ t ∈ range T, c t^2 / (4*((t:ℝ)+1+a))) ≤ (T:ℝ) / (4*a) := by
    calc
      _ ≤ ∑ _t ∈ range T, (1:ℝ)/(4*a) := by
        refine sum_le_sum fun t ht => ?_
        have hg := abs_le.mp (hc t (mem_range.mp ht))
        exact div_le_div₀ (by norm_num) (by nlinarith [hg.1,hg.2])
          (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) t])
      _ = _ := by simp [div_eq_mul_inv]
  apply le_trans _ (h.1.trans h.2)
  change energy a c T - _ ≤ _
  linarith only [energy_sum a c ha T,err]

/-- Product wealth from one unit of capital, for any positive shift. -/
theorem pace_growth (ha : 0 < a) {T : ℕ} (hc : ∀ t < T, |c t| ≤ 1) :
    Real.exp (paceFloor a T (ktPrefix c T)) ≤ growth a c T := by
  refine (Real.exp_le_exp.mpr (pace_log a c ha hc)).trans_eq ?_
  rw [Real.exp_sum]
  refine prod_congr rfl fun t ht => Real.exp_log ?_
  have h := mem_range.mp ht
  have hh : |c t * fraction a c t| ≤ 1/2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc t h)).trans (half_range a c ha hc t h.le)
  linarith [(abs_le.mp hh).1]

theorem fraction_past (t : ℕ) (y : ℕ → ℝ) (h : ∀ j < t, y j = c j) :
    fraction a y t = fraction a c t := by
  unfold fraction ktPrefix
  rw [sum_congr rfl (fun j hj => h j (mem_range.mp hj))]

theorem pace_stake (w : ℝ) (t : ℕ) :
    stake (paced a) w c t = fraction a c t * (w * growth a c t) := by
  by_cases h : w = 0
  · simp [stake,h]
  let y := fun j => if j < t then c j else 0
  have eq : ∀ j < t, y j = c j := fun j hj => if_pos hj
  have prod : growth a y t = growth a c t := by
    apply prod_congr rfl
    intro j hj
    have lt := mem_range.mp hj
    rw [eq j lt,fraction_past a c j y (fun k hk => eq k (lt_trans hk lt))]
  rw [stake,if_neg h]
  change fraction a y t * (w * growth a y t) = _
  rw [fraction_past a c t y eq,prod]

theorem pace_bank (w : ℝ) (t : ℕ) :
    betBank (paced a) w c t = w * growth a c t := by
  induction t with
  | zero => simp [betBank,growth]
  | succ n ih =>
    unfold betBank at ih ⊢
    rw [sum_range_succ,← add_assoc,ih,pace_stake]
    unfold growth
    rw [prod_range_succ]
    ring

/-- The shifted strategy satisfies the same scalar contract as KT. -/
theorem pace_pays (ha : 0 < a) (T : ℕ) : pays (paced a) T (paceFloor a T) := by
  intro w hw y hy
  rw [pace_bank]
  exact mul_le_mul_of_nonneg_left (pace_growth a y ha hy) hw.le

theorem pace_special {T : ℕ} (ht : 1 ≤ T) (z : ℝ) :
    paceFloor ((T:ℝ)/4) T z = z^2 / (5*(T:ℝ)) - 1 := by
  have h : 0 < (T:ℝ) := by positivity
  unfold paceFloor
  rw [show 4*((T:ℝ)+(T:ℝ)/4) = 5*(T:ℝ) by ring,
    show 4*((T:ℝ)/4) = (T:ℝ) by ring,div_self h.ne']

theorem pace_root {d : ℕ} (π : Fin d → ℝ) (hp : π ∈ stdSimplex ℝ (Fin d))
    {T : ℕ} (ht : 1 ≤ T) (u : Fin d → ℝ) (hu : u ∈ stdSimplex ℝ (Fin d))
    (hs : covered π u) (z : Fin d → ℝ)
    (hz : (∑ i, π i * Real.exp (paceFloor ((T:ℝ)/4) T (z i))) ≤ 1) :
    2 * (∑ i, u i * z i) ≤ Real.sqrt (20*(T:ℝ)*(finiteKL u π+1)) := by
  have hk := budget_KL π hp u hu hs (fun i => paceFloor ((T:ℝ)/4) T (z i)) hz
  simp only [pace_special ht,mul_sub,mul_one,sum_sub_distrib,hu.2,
    ← mul_div_assoc,← Finset.sum_div] at hk
  have ht' : 0 < 5 * (T:ℝ) := by positivity
  have h : (∑ i, u i * z i ^ 2) / (5 * (T:ℝ)) ≤ finiteKL u π + 1 := by linarith
  have hh := (mean_square hu z).trans ((div_le_iff₀ ht').mp h)
  exact Real.le_sqrt_of_sq_le (by nlinarith)

/-- Equation (13.9) with the horizon fixed before prediction and finite KL on the prior support. -/
theorem pace_expert {T : ℕ} (ht : 1 ≤ T)
    {d : ℕ} (π : Fin d → ℝ) (hp : π ∈ stdSimplex ℝ (Fin d))
    (L : ℝ) (hl : 0 < L) (g : ℕ → Fin d → ℝ) (hg : ∀ t < T, ∀ i, |g t i| ≤ L)
    (u : Fin d → ℝ) (hu : u ∈ stdSimplex ℝ (Fin d)) (hs : covered π u) :
    comparatorRegret (expertLoss g) (predict π L g (paced ((T:ℝ)/4))) u T ≤
      L * Real.sqrt (20*(T:ℝ)*(finiteKL u π+1)) := by
  have hr := (regret_coins π L g (paced ((T:ℝ)/4)) hp hl hg u hu).1
  rw [mul_comm 2 L,mul_assoc] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left (pace_root π hp ht u hu hs _
    (total_budget π L g _ hp hl hg (pace_pays ((T:ℝ)/4) (by positivity) T))) hl.le)

end BanditRL.OnlineExperts

import BanditRLProof.OnlineQuantile
import BanditRLProof.OnlineKTOCO

/-!
Orabona v10, pp. 218–220, (13.3)–(13.7) and Theorem 13.14.
Each account bets using past feedback only. A zero initial balance stays
inactive. The finite KL guarantee requires support inside the prior.
-/

open Finset BanditRL.OnlineLearning BanditRL.OnlineEntropy.KLBoundary BanditRL.OnlineKT
noncomputable section
namespace BanditRL.OnlineExperts
variable {d : ℕ} (π : Fin d → ℝ) (L : ℝ) (g : ℕ → Fin d → ℝ)

abbrev Bettor := ℝ → (t : ℕ) → (Fin t → ℝ) → ℝ

def stake (B : Bettor) (a : ℝ) (c : ℕ → ℝ) (t : ℕ) : ℝ :=
  if a = 0 then 0 else B a t (fun j => c j.val)

def betBank (B : Bettor) (a : ℝ) (c : ℕ → ℝ) (T : ℕ) : ℝ :=
  a + ∑ t ∈ range T, c t * stake B a c t

def posSum (x : Fin d → ℝ) : ℝ := ∑ i, max (x i) 0

def advice (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  if 0 < posSum x then max (x i) 0 / posSum x else π i

def outcome (x z : Fin d → ℝ) (i : Fin d) : ℝ :=
  let r := (∑ j, z j * advice π x j) - z i
  (if 0 < x i then r else max r 0) / (2 * L)

def coins (B : Bettor) (t : ℕ) : Fin d → ℝ :=
  outcome π L (fun i => if π i = 0 then 0 else
    B (π i) t (fun j => coins B j.val i)) (g t)
termination_by t
decreasing_by exact j.isLt

def bets (B : Bettor) (t : ℕ) (i : Fin d) : ℝ :=
  stake B (π i) (fun k => coins π L g B k i) t

def predict (B : Bettor) (t : ℕ) := advice π (bets π L g B t)

def coinTotal (B : Bettor) (T : ℕ) (i : Fin d) :=
  ktPrefix (fun t => coins π L g B t i) T

def pays (B : Bettor) (T : ℕ) (f : ℝ → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ c : ℕ → ℝ, (∀ t < T, |c t| ≤ 1) →
    a * Real.exp (f (ktPrefix c T)) ≤ betBank B a c T

def covered (u : Fin d → ℝ) : Prop := ∀ i, 0 < u i → 0 < π i

/-- Normalization or the fallback prior gives a probability distribution. -/
theorem advice_mem (hp : π ∈ stdSimplex ℝ (Fin d)) (x : Fin d → ℝ) :
    advice π x ∈ stdSimplex ℝ (Fin d) := by
  by_cases h : 0 < posSum x
  · constructor
    · intro i
      rw [advice,if_pos h]
      exact div_nonneg (le_max_right _ _) h.le
    · simp only [advice,if_pos h,← Finset.sum_div]
      exact div_self h.ne'
  · have he : advice π x = π := funext fun i => if_neg h
    exact he.symm ▸ hp

theorem scale_advice (x : Fin d → ℝ) (i : Fin d) :
    posSum x * advice π x i = max (x i) 0 := by
  unfold advice
  split
  · exact mul_div_cancel₀ _ (by assumption : 0 < posSum x).ne'
  · rename_i h
    have hi : max (x i) 0 ≤ posSum x :=
      single_le_sum (f := fun j => max (x j) 0) (fun _ _ => le_max_right _ _) (mem_univ i)
    have he := le_antisymm (le_of_not_gt h) ((le_max_right _ _).trans hi)
    rw [he,zero_mul]
    exact le_antisymm (le_max_right _ _) (hi.trans_eq he)

theorem score_range {z p : Fin d → ℝ} (hp : p ∈ stdSimplex ℝ (Fin d))
    (hz : ∀ i, |z i| ≤ L) : |∑ i, z i * p i| ≤ L := by
  calc
    _ ≤ ∑ i, |z i * p i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, L * p i := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul,abs_of_nonneg (hp.1 i)]
      exact mul_le_mul_of_nonneg_right (hz i) (hp.1 i)
    _ = _ := by rw [← Finset.mul_sum,hp.2,mul_one]

theorem outcome_bounds (hp : π ∈ stdSimplex ℝ (Fin d)) (hl : 0 < L) (x z : Fin d → ℝ)
    (hz : ∀ i, |z i| ≤ L) (i : Fin d) :
    |outcome π L x z i| ≤ 1 ∧
    (∑ j, z j * advice π x j) - z i ≤ 2 * L * outcome π L x z i := by
  have hs := abs_le.mp (score_range L (advice_mem π hp x) hz)
  have hi := abs_le.mp (hz i)
  have h : 0 < 2*L := by positivity
  unfold outcome
  dsimp only
  rw [mul_div_cancel₀ _ h.ne',abs_div,abs_of_pos h,div_le_iff₀ h,one_mul,abs_le]
  split_ifs
  · exact ⟨⟨by linarith,by linarith⟩,le_rfl⟩
  · exact ⟨⟨by exact le_trans (by linarith) (le_max_right _ _),
      max_le (by linarith) h.le⟩,le_max_left _ _⟩

/-- The sum over positive bets cancels. Each other contribution is nonpositive. -/
theorem round_budget (hp : π ∈ stdSimplex ℝ (Fin d)) (hl : 0 < L) (x z : Fin d → ℝ) :
    (∑ i, outcome π L x z i * x i) ≤ 0 := by
  let p := advice π x
  let y := ∑ j, z j * p j
  have hs : ∑ i, (y - z i) * p i = 0 := by
    simp only [sub_mul,sum_sub_distrib,← Finset.mul_sum,(advice_mem π hp x).2,p,y]
    ring
  have h : 0 < 2 * L := by positivity
  apply nonpos_of_mul_nonpos_right _ h
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i, (y - z i) * p i * posSum x := by
      refine sum_le_sum fun i _ => ?_
      rw [mul_assoc (y - z i),mul_comm (p i),scale_advice π x i,← mul_assoc]
      change 2 * L * ((if 0 < x i then y - z i else max (y - z i) 0) / (2*L)) * x i ≤ _
      rw [mul_div_cancel₀ _ h.ne']
      split
      · rename_i hi
        rw [max_eq_left hi.le]
      · rename_i hi
        rw [max_eq_right (le_of_not_gt hi),mul_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (le_of_not_gt hi)
    _ = 0 := by rw [← Finset.sum_mul,hs,zero_mul]

/-- A unit exponential budget bounds the comparator mean by finite KL on its support. -/
theorem budget_KL (hp : π ∈ stdSimplex ℝ (Fin d)) (u : Fin d → ℝ)
    (hu : u ∈ stdSimplex ℝ (Fin d)) (hs : covered π u)
    (z : Fin d → ℝ) (hz : (∑ i, π i * Real.exp (z i)) ≤ 1) :
    (∑ i, u i * z i) ≤ finiteKL u π := by
  have row (i) : u i * z i - u i * Real.log (u i / π i) + u i ≤ π i * Real.exp (z i) := by
    rcases (hu.1 i).eq_or_lt with h|h
    · rw [← h,zero_mul,zero_mul,sub_zero,add_zero]
      exact mul_nonneg (hp.1 _) (Real.exp_pos _).le
    · have hi := hs i h
      have w := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (z i - Real.log (u i / π i))) h.le
      rw [Real.exp_sub,Real.exp_log (div_pos h hi),div_div_eq_mul_div,mul_div_cancel₀ _ h.ne'] at w
      linarith
  have h := (sum_le_sum (s := univ) (fun i _ => row i)).trans hz
  rw [sum_add_distrib,sum_sub_distrib,hu.2] at h
  unfold finiteKL
  linarith

theorem budget_map (hp : π ∈ stdSimplex ℝ (Fin d)) (u : Fin d → ℝ)
    (hu : u ∈ stdSimplex ℝ (Fin d)) (hs : covered π u)
    (c : Fin d → ℝ) (f h : ℝ → ℝ)
    (hz : (∑ i, π i * Real.exp (f (c i))) ≤ 1)
    (hh : ConcaveOn ℝ Set.univ h) (hm : Monotone h) (he : ∀ z, z ≤ h (f z)) :
    (∑ i, u i * c i) ≤ h (finiteKL u π) := by
  have hj := hh.le_map_sum (t := univ) (w := u) (p := fun i => f (c i))
    (fun i _ => hu.1 i) hu.2 (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hj
  exact (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (he (c i)) (hu.1 i))).trans
    (hj.trans (hm (budget_KL π hp u hu hs _ hz)))

section
variable (B : Bettor)

theorem update_coins (t : ℕ) :
    coins π L g B t = outcome π L (bets π L g B t) (g t) := by
  rw [coins]
  rfl

/-- Predictions agree whenever the losses strictly before this round agree. -/
theorem predict_past (t : ℕ) (g' : ℕ → Fin d → ℝ) (hg : ∀ j < t, g j = g' j) :
    predict π L g B t = predict π L g' B t := by
  have h (k) (hk : k ≤ t) : bets π L g B k = bets π L g' B k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      funext i
      unfold bets stake
      have he : (fun j : Fin k => coins π L g B j.val i) =
          fun j : Fin k => coins π L g' B j.val i := by
        funext j
        rw [update_coins, update_coins, hg j.val (lt_of_lt_of_le j.isLt hk),
          ih j.val j.isLt (le_trans j.isLt.le hk)]
      split
      · rfl
      · exact congrArg (B (π i) k) he
  rw [predict,predict,h t le_rfl]

variable {T : ℕ} {f : ℝ → ℝ}

theorem copy_pays (hp : π ∈ stdSimplex ℝ (Fin d)) (hl : 0 < L)
    (hg : ∀ t < T, ∀ i, |g t i| ≤ L) (hb : pays B T f) (i : Fin d) :
    π i * Real.exp (f (coinTotal π L g B T i)) ≤
      betBank B (π i) (fun t => coins π L g B t i) T := by
  rcases (hp.1 i).eq_or_lt with h|h
  · simp [betBank,stake,h.symm]
  · apply hb _ h
    intro t ht
    rw [update_coins]
    exact (outcome_bounds π L hp hl _ _ (hg t ht) i).1

/-- Sum the wealth floors and charge each round to its nonpositive gain. -/
theorem total_budget (hp : π ∈ stdSimplex ℝ (Fin d)) (hl : 0 < L)
    (hg : ∀ t < T, ∀ i, |g t i| ≤ L) (hb : pays B T f) :
    (∑ i, π i * Real.exp (f (coinTotal π L g B T i))) ≤ 1 := by
  refine (sum_le_sum (s := univ) (fun i _ => copy_pays π L g B hp hl hg hb i)).trans ?_
  simp only [betBank,sum_add_distrib,hp.2,add_le_iff_nonpos_right]
  rw [Finset.sum_comm]
  refine sum_nonpos fun t _ => ?_
  change ∑ i, coins π L g B t i * bets π L g B t i ≤ 0
  rw [update_coins]
  exact round_budget π L hp hl _ _

end

section
variable (B : Bettor) {T : ℕ} {f : ℝ → ℝ}

theorem regret_coins (hp : π ∈ stdSimplex ℝ (Fin d)) (hl : 0 < L)
    (hg : ∀ t < T, ∀ i, |g t i| ≤ L) (u : Fin d → ℝ) (hu : u ∈ stdSimplex ℝ (Fin d)) :
    comparatorRegret (expertLoss g) (predict π L g B) u T ≤
      2 * L * (∑ i, u i * coinTotal π L g B T i) ∧
    (∑ i, u i * coinTotal π L g B T i) ≤ (T:ℝ) := by
  constructor
  · unfold comparatorRegret
    rw [← Finset.sum_sub_distrib]
    simp only [coinTotal,ktPrefix,Finset.mul_sum]
    rw [Finset.sum_comm (s := (univ : Finset (Fin d)))]
    apply sum_le_sum
    intro t ht
    let y := expertLoss g t (predict π L g B t)
    calc
      _ = ∑ i, u i * (y - g t i) := by
        simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul,hu.2,one_mul]
        simp [expertLoss,y,mul_comm]
      _ ≤ _ := by
        refine sum_le_sum fun i _ => ?_
        rw [mul_left_comm (2 * L),update_coins]
        exact mul_le_mul_of_nonneg_left
          (outcome_bounds π L hp hl _ _ (hg t (mem_range.mp ht)) i).2 (hu.1 i)
  · have hc (i : Fin d) : coinTotal π L g B T i ≤ (T:ℝ) := by
      unfold coinTotal ktPrefix
      calc
        _ ≤ ∑ _t ∈ range T, (1 : ℝ) := by
          refine sum_le_sum fun t ht => ?_
          change coins π L g B t i ≤ 1
          rw [update_coins]
          exact (abs_le.mp (outcome_bounds π L hp hl _ _ (hg t (mem_range.mp ht)) i).1).2
        _ = _ := by simp
    calc
      _ ≤ ∑ i, u i * (T:ℝ) := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i) (hu.1 i)
      _ = _ := by rw [← Finset.sum_mul,hu.2,one_mul]

/-- Theorem 13.14 with an explicit finite KL condition and a universal linear bound. -/
theorem expert_bound (hp : π ∈ stdSimplex ℝ (Fin d)) (hl : 0 < L)
    (hg : ∀ t < T, ∀ i, |g t i| ≤ L) (hb : pays B T f)
    (u : Fin d → ℝ) (hu : u ∈ stdSimplex ℝ (Fin d)) :
    comparatorRegret (expertLoss g) (predict π L g B) u T ≤ 2 * L * (T:ℝ) ∧
    (covered π u →
      ∀ h : ℝ → ℝ, ConcaveOn ℝ Set.univ h → Monotone h →
      (∀ z, z ≤ h (f z)) →
      comparatorRegret (expertLoss g) (predict π L g B) u T ≤ 2 * L * h (finiteKL u π)) := by
  obtain ⟨hr,hc⟩ := regret_coins π L g B hp hl hg u hu
  have h : 0 ≤ 2 * L := by positivity
  refine ⟨hr.trans (mul_le_mul_of_nonneg_left hc h),?_⟩
  intro hs k hk hm he
  exact hr.trans (mul_le_mul_of_nonneg_left
    (budget_map π hp u hu hs _ f k (total_budget π L g B hp hl hg hb) hk hm he) h)

end

end BanditRL.OnlineExperts

import BanditRLProof.OnlineBettingReduction

/-!
Orabona v10, p. 220, Algorithm 13.4 and the subsequent regret bound.
Apply the exponential budget to the second moment directly. The final
rank guarantee also uses Remark 13.13 and is a derived corollary.
-/

open Finset BanditRL.OnlineLearning BanditRL.OnlineEntropy.KLBoundary BanditRL.OnlineKT
noncomputable section
namespace BanditRL.OnlineExperts
variable {d : ℕ} (π : Fin d → ℝ) (L : ℝ) (g : ℕ → Fin d → ℝ)

def ktBettor : Bettor := fun a t past =>
  ktPredict a 1 (fun j => if hj : j < t then -past ⟨j,hj⟩ else 0) t

def logFloor (T : ℕ) (z : ℝ) := z^2 / (2 * (T:ℝ)) - Real.log (T:ℝ) / 2 - 1

theorem kt_stake (a : ℝ) (c : ℕ → ℝ) (t : ℕ) :
    stake ktBettor a c t = ktPrefix c t / ((t:ℝ)+1) * ktWealth a c t := by
  by_cases ha : a = 0
  · have zero (k : ℕ) : ktWealth 0 c k = 0 := by
      induction k with
      | zero => rfl
      | succ n ih => rw [ktWealth,ih,zero_mul]
    simp [stake,ha,zero]
  · rw [stake,if_neg ha]
    unfold ktBettor
    rw [ktPredict_past a 1 _ (fun i => -c i) t (by intro j hj; simp [hj])]
    simp [ktPredict]

theorem kt_bank (a : ℝ) (c : ℕ → ℝ) (t : ℕ) :
    betBank ktBettor a c t = ktWealth a c t := by
  induction t with
  | zero => simp [betBank,ktWealth]
  | succ n ih =>
    unfold betBank at ih ⊢
    rw [sum_range_succ,← add_assoc,ih,kt_stake,ktWealth]
    ring

/-- Algorithm 13.4 in zero-based rounds. The denominator counts the upcoming round. -/
theorem kt_bets (t : ℕ) (i : Fin d) :
    bets π L g ktBettor t i =
      coinTotal π L g ktBettor t i / ((t:ℝ)+1) *
        (π i + ∑ j ∈ range t, coins π L g ktBettor j i * bets π L g ktBettor j i) := by
  let c := fun j => coins π L g ktBettor j i
  change stake ktBettor (π i) c t = ktPrefix c t / _ * betBank ktBettor (π i) c t
  rw [kt_stake,kt_bank]

/-- The scalar KT wealth floor applies to the actual feedback sequence. -/
theorem kt_pays (T : ℕ) (ht : 1 ≤ T) : pays ktBettor T (logFloor T) := by
  intro a ha c hc
  rw [kt_bank]
  obtain ⟨hu,hl⟩ := ktWealth_two_step a ha c T ht hc
  exact hl.trans hu

theorem mean_square {u : Fin d → ℝ} (hu : u ∈ stdSimplex ℝ (Fin d)) (z : Fin d → ℝ) :
    (∑ i, u i * z i)^2 ≤ ∑ i, u i * z i ^ 2 := by
  let m := ∑ i, u i * z i
  have h (i) : (u i * z i) * (2*m) - u i * m^2 ≤ u i * z i ^ 2 := by
    nlinarith [mul_nonneg (hu.1 i) (sq_nonneg (z i - m))]
  have hh := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_sub_distrib,← Finset.sum_mul,← Finset.sum_mul,hu.2] at hh
  change m^2 ≤ _
  change m * (2*m) - 1 * m^2 ≤ _ at hh
  linarith

theorem root_bound (hp : π ∈ stdSimplex ℝ (Fin d)) {T : ℕ} (ht : 1 ≤ T)
    (u : Fin d → ℝ) (hu : u ∈ stdSimplex ℝ (Fin d)) (hs : covered π u)
    (z : Fin d → ℝ) (hz : (∑ i, π i * Real.exp (logFloor T (z i))) ≤ 1) :
    2 * (∑ i, u i * z i) ≤ Real.sqrt (8 * (T:ℝ) * (finiteKL u π + Real.log (T:ℝ) / 2 + 1)) := by
  have hk := budget_KL π hp u hu hs (fun i => logFloor T (z i)) hz
  simp only [logFloor,mul_sub,mul_one,sum_sub_distrib,← Finset.sum_mul,hu.2,one_mul,
    ← mul_div_assoc,← Finset.sum_div] at hk
  have ht' : 0 < 2 * (T:ℝ) := by positivity
  have h : (∑ i, u i * z i ^ 2) / (2 * (T:ℝ)) ≤
      finiteKL u π + Real.log (T:ℝ) / 2 + 1 := by linarith
  have hh := (mean_square hu z).trans ((div_le_iff₀ ht').mp h)
  exact Real.le_sqrt_of_sq_le (by nlinarith)

/-- The KT bound follows by controlling the second moment under the comparator. -/
theorem kt_advice_regret (hp : π ∈ stdSimplex ℝ (Fin d)) (hl : 0 < L)
    {T : ℕ} (ht : 1 ≤ T) (hg : ∀ t < T, ∀ i, |g t i| ≤ L)
    (u : Fin d → ℝ) (hu : u ∈ stdSimplex ℝ (Fin d)) :
    comparatorRegret (expertLoss g) (predict π L g ktBettor) u T ≤ 2 * L * (T:ℝ) ∧
    (covered π u →
      comparatorRegret (expertLoss g) (predict π L g ktBettor) u T ≤
        L * Real.sqrt (8 * (T:ℝ) * (finiteKL u π + Real.log (T:ℝ) / 2 + 1))) := by
  obtain ⟨hr,hc⟩ := regret_coins π L g ktBettor hp hl hg u hu
  refine ⟨hr.trans (mul_le_mul_of_nonneg_left hc (by positivity)),?_⟩
  intro hs
  rw [mul_comm 2 L,mul_assoc] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left (root_bound π hp ht u hu hs _
    (total_budget π L g ktBettor hp hl hg (kt_pays T ht))) hl.le)


section
variable {d : ℕ} (L : ℝ) (g : ℕ → Fin d → ℝ) (T : ℕ)

/-- Derived from Remark 13.13 and Algorithm 13.4, uniformly over ties and fractions. -/
theorem kt_rank_results :   2 ≤ d → 0 < L → 1 ≤ T → (∀ t < T, ∀ i, |g t i| ≤ L) →
  ∀ ε : ℝ, 1 / (d:ℝ) ≤ ε → ε ≤ 1 →
  let p := predict (uniformLaw d) L g ktBettor
  (∃ σ : Equiv.Perm (Fin d), Monotone (totalLoss g T ∘ σ)) ∧
  (∃ j : Fin d, j.val + 1 = ⌈ε * (d:ℝ)⌉₊) ∧
  ∀ σ : Equiv.Perm (Fin d), Monotone (totalLoss g T ∘ σ) →
    ∀ j : Fin d, j.val + 1 = ⌈ε * (d:ℝ)⌉₊ →
      rankRegret g p T σ j ≤ comparatorRegret (expertLoss g) p (prefixLaw σ j) T ∧
      comparatorRegret (expertLoss g) p (prefixLaw σ j) T ≤
        L * Real.sqrt (8 * (T:ℝ) * (Real.log ((d:ℝ) / ((j.val:ℝ)+1)) + Real.log (T:ℝ) / 2 + 1)) ∧
      rankRegret g p T σ j ≤
        L * Real.sqrt (8 * (T:ℝ) * (Real.log (1 / ε) + Real.log (T:ℝ) / 2 + 1)) := by
  intro hd hl ht hg ε he hu p
  refine ⟨⟨_,Tuple.monotone_sort (totalLoss g T)⟩,valid_rank hd he hu,?_⟩
  intro σ hs j hj
  let F := fun x : ℝ => L * Real.sqrt (8 * (T:ℝ) * (x + Real.log (T:ℝ)/2 + 1))
  have hF : Monotone F := by
    intro x y h
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (by linarith : x + Real.log (T:ℝ)/2 + 1 ≤
        y + Real.log (T:ℝ)/2 + 1) (by positivity))) hl.le
  have bound (u : Fin d → ℝ) (hu' : u ∈ stdSimplex ℝ (Fin d)) :
      comparatorRegret (expertLoss g) p u T ≤ F (finiteKL u (uniformLaw d)) := by
    have hd' : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
    exact (kt_advice_regret (uniformLaw d) L g (uniform_mem hd) hl ht hg u hu').2
      (fun i _ => one_div_pos.mpr hd')
  obtain ⟨h1,h2,h3⟩ := quantile_transfer g p T hd σ hs F (hF.monotoneOn _) bound he j hj
  exact ⟨h1,h2,h1.trans (h2.trans h3)⟩

end

end BanditRL.OnlineExperts

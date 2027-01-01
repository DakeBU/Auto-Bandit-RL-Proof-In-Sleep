import BanditRLProof.OnlineKTWealth
/-!
Orabona v10, pp. 207–209, the nonnegativity observation of Remark 13.1,
Theorem 13.2 and Lemma 13.3. A fixed fraction is chosen in hindsight.
Allow zero factors when comparing fractions. Only the maximum and the
wealth actually earned need to be positive to take logarithms.
-/

open Finset
noncomputable section
namespace BanditRL.OnlineKT

/-- Final wealth per unit of capital when the same fraction is used every round. -/
def fixedFactor (c : ℕ → ℝ) (T : ℕ) (b : ℝ) : ℝ :=
  ∏ i ∈ range T, (1 + b * c i)

/-- Use the signed empirical mean in hindsight. -/
def bestFactor (c : ℕ → ℝ) (T : ℕ) : ℝ :=
  fixedFactor c T (ktPrefix c T / T)

variable {T : ℕ} {c : ℕ → ℝ}

/-- Remark 13.1 and its converse for the nonnegativity of every one-step factor. -/
theorem feasible :
  ∀ b : ℝ, |b| ≤ 1 ↔ ∀ z : ℝ, |z| ≤ 1 → 0 ≤ 1 + b * z := by
  intro b
  constructor
  · intro h z hz
    have e : |b*z| ≤ 1 := by
      rw [abs_mul]
      simpa using mul_le_mul h hz (abs_nonneg z) zero_le_one
    linarith only [(abs_le.mp e).1]
  · intro h
    exact abs_le.mpr ⟨by linarith [h 1 (by norm_num)],by linarith [h (-1) (by norm_num)]⟩

/-- Collect the positive and negative outcomes into two natural exponents. -/
theorem outcome_counts (h : ∀ i < T, c i = 1 ∨ c i = -1) :
    ∃ a b : ℕ, (a:ℝ) + b = T ∧ (a:ℝ) - b = ktPrefix c T ∧
      ∀ z : ℝ, fixedFactor c T z = (1+z)^a * (1-z)^b := by
  induction T with
  | zero => exact ⟨0,0,by simp,by simp [ktPrefix],fun z => by simp [fixedFactor]⟩
  | succ n ih =>
    obtain ⟨a,b,s,t,f⟩ := ih (fun i hi => h i (by omega))
    have step (z : ℝ) : fixedFactor c (n+1) z = (1+z)^a * (1-z)^b * (1+z*c n) := by
      rw [← f]
      exact prod_range_succ _ _
    rcases h n (by omega) with e | e
    · refine ⟨a+1,b,?_,?_,fun z => ?_⟩
      · push_cast; linarith
      · rw [ktPrefix_succ,e]; push_cast; linarith
      · rw [step,e,pow_succ]; ring
    · refine ⟨a,b+1,?_,?_,fun z => ?_⟩
      · push_cast; linarith
      · rw [ktPrefix_succ,e]; push_cast; linarith
      · rw [step,e,pow_succ]; ring

/-- Compare one power to an exponential envelope, allowing zero observations. -/
theorem power_tangent (n : ℕ) {N x y : ℝ} (hN : 0 < N) (hx : 0 ≤ x)
    (hy : N*y = 2*n) :
    x^n ≤ y^n * Real.exp (N*x/2 - n) := by
  by_cases hn : n = 0
  · subst n
    simpa using Real.one_le_exp_iff.mpr (show 0 ≤ N*x/2 by positivity)
  have hn' : 0 < (n:ℝ) := by positivity
  have h : 0 < y := pos_of_mul_pos_right (hy.symm ▸ (show 0 < (2:ℝ)*n by positivity)) hN.le
  have a := Real.add_one_le_exp (x/y - 1)
  rw [sub_add_cancel] at a
  have b := pow_le_pow_left₀ (div_nonneg hx h.le) a n
  rw [div_pow,← Real.exp_nat_mul,div_le_iff₀ (pow_pos h n)] at b
  have key : (n:ℝ)*(x/y-1) = N*x/2-n := by
    field_simp
    linarith only [congrArg (fun r : ℝ => r*x) hy]
  rw [key,mul_comm] at b
  exact b

/-- The two exponential correction terms cancel at the signed empirical mean. -/
theorem peak_power {a b : ℕ} {N C : ℝ} (hN : 0 < N)
    (hs : (a:ℝ)+b = N) (hd : (a:ℝ)-b = C) (z : ℝ) (hz : z ∈ Set.Icc (-1:ℝ) 1) :
    (1+z)^a * (1-z)^b ≤ (1+C/N)^a * (1-C/N)^b := by
  have h := mul_le_mul
    (power_tangent a hN (show 0 ≤ 1+z by linarith [hz.1])
      (show N*(1+C/N) = 2*a by field_simp;linarith))
    (power_tangent b hN (sub_nonneg.mpr hz.2)
      (show N*(1-C/N) = 2*b by field_simp;linarith))
    (pow_nonneg (sub_nonneg.mpr hz.2) b)
    (mul_nonneg (pow_nonneg (by rw [← neg_le_iff_add_nonneg',le_div_iff₀ hN]; linarith) a)
      (Real.exp_pos _).le)
  rw [mul_mul_mul_comm, ← Real.exp_add,show N*(1+z)/2-a+(N*(1-z)/2-b)=0 by linarith,
    Real.exp_zero,mul_one] at h
  exact h

/-- An absent outcome contributes one, even when its associated factor is zero. -/
theorem mass_power (a : ℕ) {N x : ℝ} (hN : 0 < N) (hx : N*x = 2*a) :
    x^a = Real.exp (a * Real.log x) := by
  by_cases ha : a = 0
  · simp [ha]
  have e : 0 < N*x := by rw [hx]; positivity
  have hp := pos_of_mul_pos_right e hN.le
  rw [Real.exp_nat_mul,Real.exp_log hp]

/-- The peak product equals the exponential of the scaled binary divergence. -/
theorem optimal_identity {a b : ℕ} {N C : ℝ} (hN : 0 < N)
    (hs : (a:ℝ)+b = N) (hd : (a:ℝ)-b = C) :
    (1+C/N)^a * (1-C/N)^b =
      Real.exp (N * BanditRLProof.KLUCB.bernoulliKLCore (1/2+C/(2*N)) (1/2)) := by
  have ha : N*(1+C/N) = 2*a := by field_simp; linarith
  have hb : N*(1-C/N) = 2*b := by field_simp; linarith
  rw [mass_power a hN ha,mass_power b hN hb,← Real.exp_add]
  have x : (1/2+C/(2*N))/(1/2) = 1+C/N := by field_simp
  have y : (1-(1/2+C/(2*N)))/(1-1/2) = 1-C/N := by field_simp; ring
  have e : N*(1/2+C/(2*N)) = a := by field_simp;linarith
  have f : N*(1-(1/2+C/(2*N))) = b := by field_simp;linarith
  rw [BanditRLProof.KLUCB.bernoulliKLCore,x,y,mul_add N,← mul_assoc,← mul_assoc N,e,f]

/-- The signed total lies between minus the horizon and the horizon. -/
theorem signed_prefix (h : ∀ i < T, c i = 1 ∨ c i = -1) :
    |ktPrefix c T| ≤ (T:ℝ) := by
  obtain ⟨a,b,s,t,_⟩ := outcome_counts h
  rw [← t,← s]
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) a],
    by linarith [Nat.cast_nonneg (α := ℝ) b]⟩

/-- Identify the empirical fraction payoff before bounding the divergence. -/
theorem best_identity (ht : 1 ≤ T) (h : ∀ i < T, c i = 1 ∨ c i = -1) :
    bestFactor c T = Real.exp ((T:ℝ) * BanditRLProof.KLUCB.bernoulliKLCore
      (1/2+ktPrefix c T/(2*T)) (1/2)) := by
  obtain ⟨a,b,s,t,f⟩ := outcome_counts h
  rw [bestFactor,f]
  exact optimal_identity (by positivity) s t

/-- Lemma 13.3. A best fixed fraction, the attained product and its exponential lower bound. -/
theorem binary_peak :
  ∀ (c : ℕ → ℝ) (T : ℕ), 1 ≤ T → (∀ i < T, c i = 1 ∨ c i = -1) →
    let C := ktPrefix c T
    C / T ∈ Set.Icc (-1:ℝ) 1 ∧
    IsGreatest (fixedFactor c T '' Set.Icc (-1:ℝ) 1) (bestFactor c T) ∧
    bestFactor c T =
      (1 + C / T) ^ (((T:ℝ) + C) / 2) * (1 - C / T) ^ (((T:ℝ) - C) / 2) ∧
    Real.exp (C^2 / (2*T)) ≤ bestFactor c T := by
  intro c T ht h C
  obtain ⟨a,b,s,t,f⟩ := outcome_counts h
  have hp : 0 < (T:ℝ) := by positivity
  have hc := signed_prefix h
  obtain ⟨lo,hi⟩ := abs_le.mp hc
  have hm : C / T ∈ Set.Icc (-1:ℝ) 1 :=
    ⟨(le_div_iff₀ hp).mpr (by simpa [C] using lo),(div_le_iff₀ hp).mpr (by simpa [C] using hi)⟩
  refine ⟨hm,⟨⟨_,hm,rfl⟩,?_⟩,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    rw [bestFactor,f,f]
    exact peak_power hp s t z hz
  · have e : ((T:ℝ)+C)/2 = a := by unfold C;linarith
    have g : ((T:ℝ)-C)/2 = b := by unfold C;linarith
    rw [bestFactor,f,e,g,Real.rpow_natCast,Real.rpow_natCast]
  · rw [best_identity ht h]
    exact Real.exp_le_exp.mpr
      (BanditRL.OnlineEntropy.KLBoundary.scaled_binary_use T C (by exact_mod_cast ht) hc)

/-- Theorem 13.2. Logarithmic comparison with the best fixed fraction on every binary path. -/
theorem kt_binary_log :
  ∀ (ε : ℝ), 0 < ε → ∀ (c : ℕ → ℝ) (T : ℕ), 1 ≤ T →
    (∀ i < T, c i = 1 ∨ c i = -1) →
    0 < ktWealth ε c T ∧ 0 < ε * bestFactor c T ∧
    IsGreatest ((fun b => ε * fixedFactor c T b) '' Set.Icc (-1:ℝ) 1)
      (ε * bestFactor c T) ∧
    Real.log (ε * bestFactor c T) - (1/2) * Real.log T - 1 ≤ Real.log (ktWealth ε c T) := by
  intro ε hε c T ht h
  have hc (i : ℕ) (hi : i < T) : |c i| ≤ 1 := by
    rcases h i hi with e | e <;> simp [e]
  obtain ⟨hm,hmax,_,_⟩ := binary_peak c T ht h
  have hw := (ktPotential_kl_lower ε hε T ht _ (signed_prefix h)).trans
    (ktPotential_le_wealth ε hε c T hc)
  have hp := (mul_pos hε (Real.exp_pos _)).trans_le hw
  have hb : 0 < bestFactor c T := by rw [best_identity ht h];exact Real.exp_pos _
  refine ⟨hp,mul_pos hε hb,⟨⟨_,hm,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact mul_le_mul_of_nonneg_left (hmax.2 ⟨z,hz,rfl⟩) hε.le
  · have l := Real.log_le_log (mul_pos hε (Real.exp_pos _)) hw
    rw [Real.log_mul hε.ne' (Real.exp_pos _).ne',Real.log_exp] at l
    rw [Real.log_mul hε.ne' hb.ne',best_identity ht h,Real.log_exp]
    linarith only [l]

end BanditRL.OnlineKT

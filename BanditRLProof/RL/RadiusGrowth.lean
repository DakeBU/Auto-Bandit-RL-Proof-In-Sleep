import BanditRLProof.RL.PrefixConfidence

/-!
Agarwal et al., June 27, 2026. A quantitative reading of the final order statement of Corollary A.17,
p. 196. Polynomial parameter control gives an explicit logarithmic term and a separate regularizer.
-/

open Filter BanditRLProof.RL.StageConfidence

noncomputable section

namespace BanditRLProof.RL.UniformLoss

theorem envelope_log (R c x : ℝ) (a k : ℕ) (hr : 1 ≤ R) (hc : 0 ≤ c)
    (hk : 1 + c ≤ R^k) (hx : 0 ≤ x) (hb : x ≤ R^a) :
    Real.log (1 + c * x) ≤ ((a:ℝ) + k) * Real.log R := by
  have h : 1 + c * x ≤ R^(a+k) := by
    calc
      _ ≤ R^a + c * R^a :=
        add_le_add (one_le_pow₀ hr) (mul_le_mul_of_nonneg_left hb hc)
      _ = R^a * (1 + c) := by ring
      _ ≤ R^a * R^k := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = _ := (pow_add R a k).symm
  apply (Real.log_le_log (by positivity) h).trans_eq
  rw [Real.log_pow,Nat.cast_add]

theorem entropy_growth (d K q : ℕ) (l L B R : ℝ)
    (hd : 0 < d) (hl : 1 ≤ l) (hL : 0 < L) (hB : 0 < B) (hR : 2 ≤ R)
    (hdR : (d:ℝ) ≤ R) (hKR : (K:ℝ) ≤ R) (hLR : L ≤ R^q) (hBR : B ≤ R^q) :
    d * Real.log (1 + 6 * L * Real.sqrt K) +
      Real.log (1 + 6 * B * Real.sqrt K / Real.sqrt l) +
      ((d : ℝ) * (d + 1) / 2) * Real.log (1 + 18 * B^2 * Real.sqrt d * K / l) ≤
    (d:ℝ)^2 * ((4*q+15) * Real.log R) := by
  have hr : 1 ≤ R := by linarith
  have hr' : 0 < R := zero_lt_one.trans_le hr
  have hr2 : R ≤ R^2 := by nlinarith
  have h3 : 1 + (6:ℝ) ≤ R^3 := by
    exact (show (1:ℝ) + 6 ≤ 2^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hR _)
  have h5 : 1 + (18:ℝ) ≤ R^5 := by
    exact (show (1:ℝ) + 18 ≤ 2^5 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hR _)
  have hsK := Real.sqrt_le_iff.mpr ⟨hr'.le,hKR.trans hr2⟩
  have hsd := Real.sqrt_le_iff.mpr ⟨hr'.le,hdR.trans hr2⟩
  have hsl : 1 ≤ Real.sqrt l := by simpa using Real.sqrt_le_sqrt hl
  have ha : Real.log (1 + 6 * L * Real.sqrt K) ≤ ((q:ℝ)+4) * Real.log R := by
    rw [mul_assoc]
    have h := envelope_log R 6 (L * Real.sqrt K) (q+1) 3 hr (by norm_num) h3
      (by positivity) (by rw [pow_succ]; exact mul_le_mul hLR hsK (by positivity) (by positivity))
    push_cast at h
    linarith
  have hb : Real.log (1 + 6 * B * Real.sqrt K / Real.sqrt l) ≤ ((q:ℝ)+4) * Real.log R := by
    have h0 := div_le_self (by positivity : 0 ≤ 6 * B * Real.sqrt K) hsl
    apply (Real.log_le_log (by positivity) (add_le_add_right h0 1)).trans
    rw [mul_assoc]
    have h := envelope_log R 6 (B * Real.sqrt K) (q+1) 3 hr (by norm_num) h3
      (by positivity) (by rw [pow_succ]; exact mul_le_mul hBR hsK (by positivity) (by positivity))
    push_cast at h
    linarith
  have hc : Real.log (1 + 18 * B^2 * Real.sqrt d * K / l) ≤
      (2*(q:ℝ)+7) * Real.log R := by
    have h0 := div_le_self (by positivity : 0 ≤ 18 * B^2 * Real.sqrt d * K) hl
    apply (Real.log_le_log (by positivity) (add_le_add_right h0 1)).trans
    rw [mul_assoc (18:ℝ) _ (Real.sqrt d),mul_assoc (18:ℝ)]
    have hu : B^2 * Real.sqrt d * K ≤ R^(q*2+2) := by
      rw [pow_succ R,pow_succ R,pow_mul R]
      gcongr
    have h := envelope_log R 18 (B^2 * Real.sqrt d * K) (q*2+2) 5 hr (by norm_num) h5
      (by positivity) hu
    push_cast at h
    linarith
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hh := Real.log_nonneg hr
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg d)) hb)
    (mul_le_mul_of_nonneg_left hc (by positivity))).trans
  have h1 : (d:ℝ) ≤ (d:ℝ)^2 := by nlinarith
  have h2 : (d:ℝ) * (d+1) / 2 ≤ (d:ℝ)^2 := by nlinarith
  have a := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ((q:ℝ)+4) * Real.log R)
  have b := le_mul_of_one_le_left (by positivity : 0 ≤ ((q:ℝ)+4) * Real.log R) (hd1.trans h1)
  have c := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (2*(q:ℝ)+7) * Real.log R)
  linarith only [a,b,c]

theorem radius_growth :
  ∀ (d K q : ℕ) (l H p N L B R : ℝ),
    0 < d → 2 ≤ K → 1 ≤ l → 1 ≤ H → 0 < p → p < 1 → 1 ≤ N → 0 < L → 0 < B →
    2 ≤ R → (d : ℝ) ≤ R → (K : ℝ) ≤ R → 1/p ≤ R → L ≤ R ^ q → B ≤ R ^ q →
    Real.log N ≤ d * Real.log (1 + 6 * L * Real.sqrt K) +
      Real.log (1 + 6 * B * Real.sqrt K / Real.sqrt l) +
      ((d : ℝ) * (d + 1) / 2) * Real.log (1 + 18 * B^2 * Real.sqrt d * K / l) →
    radius d K l H p N ≤ H * d *
      (Real.sqrt ((8 * (q : ℝ) + 34) * Real.log R) + 2 + Real.sqrt l) := by
  intro d K q l H p N L B R hd _ hl hH hp _ hN hL hB hR hdR hKR hpR hLR hBR hlog
  have he := hlog.trans (entropy_growth d K q l L B R hd hl hL hB hR hdR hKR hLR hBR)
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd2 : (d:ℝ) ≤ (d:ℝ)^2 := by nlinarith
  have hr : 1 ≤ R := by linarith
  have hpos := Real.log_nonneg hr
  have hx : Real.log (1 + (K:ℝ)/l) ≤ 2 * Real.log R := by
    have h : 1 + (K:ℝ)/l ≤ R^2 := by
      have hk := (div_le_self (Nat.cast_nonneg K) hl).trans hKR
      nlinarith
    apply (Real.log_le_log (by positivity) h).trans_eq
    rw [Real.log_pow]
    norm_num
  have hy : Real.log (N/p) ≤ Real.log N + Real.log R := by
    rw [← mul_one_div N p,Real.log_mul (by linarith : N ≠ 0) (by positivity)]
    exact add_le_add_right (Real.log_le_log (by positivity) hpR) _
  have hs : (d:ℝ) * Real.log (1 + (K:ℝ)/l) + 2 * Real.log (N/p) ≤
      ((d:ℝ) * Real.sqrt ((8*(q:ℝ)+34) * Real.log R))^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have a := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg d)
    have b := mul_le_mul_of_nonneg_right hd2 hpos
    have c := le_mul_of_one_le_left hpos (hd1.trans hd2)
    linarith only [he,hy,a,b,c]
  have h := Real.sqrt_le_iff.mpr ⟨by positivity,hs⟩
  have hh := mul_le_mul_of_nonneg_left h (zero_le_one.trans hH)
  have hb := Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg d,hd2⟩
  have ht := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ Real.sqrt l * H)
  have hu := one_le_mul_of_one_le_of_one_le hH hd1
  unfold radius
  linarith only [hh,ht,hu]

end BanditRLProof.RL.UniformLoss

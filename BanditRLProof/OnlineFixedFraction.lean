import BanditRLProof.OnlinePathPrice

/-!
Francesco Orabona, arXiv 1912.13213v10, Remark 5.6, pp. 55–56.
Compare the given policy with the best constant fraction on one witness sequence.
-/

open Finset BanditRLProof.KLUCB BanditRL.OnlineExperts BanditRL.OnlineKT BanditRL.OnlineBinomial
noncomputable section
namespace BanditRL.OnlineLower

theorem remark_5_6 (T q : ℕ) (ht : 1 ≤ T) (hev : Even T) (hq : 0 < q) (h : 2*q ≤ T)
    (L ε : ℝ) (hL : 0 < L) (he : 0 < ε) (B : Bettor)
    (safe : ∀ c : ℕ → ℝ, (∀ t < T, c t = -L ∨ c t = L) → 0 ≤ betBank B ε c T) :
    ∃ c : ℕ → ℝ, (∀ t < T, c t = -L ∨ c t = L) ∧ 2*(q:ℝ)*L ≤ |ktPrefix c T| ∧
      empiricalRate c T L ∈ Set.Icc (-1/L) (1/L) ∧
      IsGreatest ((fun z => ε * fixedFactor c T z) '' Set.Icc (-1/L) (1/L))
        (ε * fixedFactor c T (empiricalRate c T L)) ∧
      betBank B ε c T ≤ imbalancePrice T L (ktPrefix c T) * (ε * fixedFactor c T (empiricalRate c T L)) := by
  obtain ⟨c,hc,hg,hu,_⟩ := theorem_5_5 T q ht hev hq h L ε hL he B safe
  obtain ⟨hr,hm⟩ := scaled_maximum c T L hL ht hc ε he.le
  exact ⟨c,hc,hg,hr,hm,hu.trans (path_wealth_comparison T q ht L hL c hc hg ε he.le)⟩

theorem fraction_hindsight_bound (T q : ℕ) (ht : 1 ≤ T) (hev : Even T) (hq : 0 < q) (h : 2*q ≤ T)
    (L ε : ℝ) (hL : 0 < L) (he : 0 < ε) (β : Bettor)
    (hb : ∀ c : ℕ → ℝ, (∀ t < T, c t = -L ∨ c t = L) → ∀ t < T, |β ε t (fun j => c j.val)| ≤ 1/L) :
    ∃ c : ℕ → ℝ, (∀ t < T, c t = -L ∨ c t = L) ∧ 2*(q:ℝ)*L ≤ |ktPrefix c T| ∧
      empiricalRate c T L ∈ Set.Icc (-1/L) (1/L) ∧
      IsGreatest ((fun z => ε * fixedFactor c T z) '' Set.Icc (-1/L) (1/L))
        (ε * fixedFactor c T (empiricalRate c T L)) ∧
      ε * (∏ t ∈ range T, (1 + c t * β ε t (fun j => c j.val))) ≤
        imbalancePrice T L (ktPrefix c T) * (ε * fixedFactor c T (empiricalRate c T L)) := by
  obtain ⟨c,hc,hg,hr,hm,hu⟩ := remark_5_6 T q ht hev hq h L ε hL he (fractionStakes β)
    (fun c hc => fraction_bank_safe β L ε hL he c T hc (hb c hc))
  rw [fraction_bank_product β ε he c T] at hu
  exact ⟨c,hc,hg,hr,hm,hu⟩

end BanditRL.OnlineLower

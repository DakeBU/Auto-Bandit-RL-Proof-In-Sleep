import BanditRLProof.OnlineFixedFraction
import Tests.OnlineOffsetWindow
import Tests.OnlinePathPrice
import Mathlib.Tactic

open Finset BanditRLProof.KLUCB BanditRL.OnlineExperts BanditRL.OnlineKT BanditRL.OnlineBinomial
noncomputable section
namespace Tests.OnlineFixedFractionCanary

open BanditRL.OnlineLower Tests.OnlineOffsetWindowCanary Tests.OnlinePathPriceCanary

theorem zero_comparison :
    3*(0:ℝ)/2 * (2*1/Real.sqrt 3+1) * Real.exp (3*bernoulliKLCore (1/2+1/3) (1/2)) ≤
      imbalancePrice 3 2 (ktPrefix (fun _ => 2) 3) *
        (0 * fixedFactor (fun _ => 2) 3 (empiricalRate (fun _ => 2) 3 2)) := by
  simpa only [Nat.cast_one,Nat.cast_ofNat] using path_wealth_comparison 3 1 (by decide) 2
    (by norm_num) (fun _ => 2) (by simp) (by norm_num [ktPrefix,sum_range_succ]) 0 le_rfl

theorem abstain (ε : ℝ) (c : ℕ → ℝ) (T : ℕ) :
    betBank (fun _ _ _ => 0) ε c T = ε := by
  simp [betBank, stake]

theorem endpoint_witness :
    ∃ c : ℕ → ℝ, (∀ i < 2, c i = -2 ∨ c i = 2) ∧ |ktPrefix c 2| = 4 ∧
      IsGreatest ((fun b => 7 * fixedFactor c 2 b) '' Set.Icc (-1/2) (1/2))
        (7 * fixedFactor c 2 (empiricalRate c 2 2)) ∧
      7 ≤ imbalancePrice 2 2 (ktPrefix c 2) * (7 * fixedFactor c 2 (empiricalRate c 2 2)) := by
  obtain ⟨c,hc,hg,_,hm,hu⟩ := remark_5_6 2 1 (by decide) (by decide) (by decide)
    (by decide) 2 7 (by norm_num) (by norm_num) (fun _ _ _ => 0)
    (by intro c _; rw [abstain]; norm_num)
  rw [abstain] at hu
  have hl := scaled_prefix_cap 2 2 (by norm_num) c hc
  norm_num at hg hl
  exact ⟨c,hc,le_antisymm hl hg,hm,hu⟩

theorem all_in_fraction :
    ∃ c : ℕ → ℝ, (∀ i < 4, c i = -2 ∨ c i = 2) ∧
      3 * (∏ t ∈ range 4, (1+c t * (1/2))) ≤
        imbalancePrice 4 2 (ktPrefix c 4) * (3 * fixedFactor c 4 (empiricalRate c 4 2)) := by
  obtain ⟨c,hc,_,_,_,hu⟩ := fraction_hindsight_bound 4 1 (by decide) (by decide)
    (by decide) (by decide) 2 3 (by norm_num) (by norm_num) (fun _ _ _ => 1/2)
    (by intro c _ t _; norm_num)
  exact ⟨c,hc,hu⟩

end Tests.OnlineFixedFractionCanary

import BanditRLProof.RL.SurvivorEnergy

open Matrix BanditRLProof.OFUL BanditRLProof.RL.LinUCB
open scoped RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.SurvivorEnergyCanary

theorem radius_required (e : ℕ → ℕ → Unit → ℝ) (h : e 0 0 () = 2) :
    () ∉ survivors 1 (Real.sqrt 1 * 1) e 1 := by
  intro hs
  have h0 := hs 0 Nat.one_pos
  norm_num [h] at h0

theorem one_round_energy (X W : Unit → EuclideanSpace ℝ (Fin 1))
    (hf : factors (fun _ _ => 1) X W 1 1) :
    (matrixNorm (regularizedPrefixFeatureGram 2 (fun _ => (X ()).ofLp) 1) (W ()))^2 ≤ 6 := by
  have hs := survivor_energy 1 1 2 1 1 1 (fun _ _ _ => 1) (fun _ _ _ => 1)
    (fun _ => ()) (by norm_num) (by intro i _ h _ g; norm_num)
    1 le_rfl () (by intro h _; norm_num) 0 Nat.one_pos X W hf
  norm_num at hs
  exact hs

end Tests.SurvivorEnergyCanary

import BanditRLProof.RL.FactorEnergy

open Matrix BanditRLProof.OFUL BanditRLProof.RL.LinUCB
open scoped RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.FactorEnergyCanary

theorem empty_prefix (w : EuclideanSpace ℝ (Fin 1)) :
    (matrixNorm (regularizedPrefixFeatureGram 3 (fun _ => w.ofLp) 0) w)^2 = 3*‖w‖^2 := by
  simpa using (factor_energy 3 (fun _ => w) 0 w (by norm_num)).2

theorem repeated_row (w : EuclideanSpace ℝ (Fin 1)) :
    (matrixNorm (regularizedPrefixFeatureGram 1 (fun _ => w.ofLp) 2) w)^2 =
      ‖w‖^2 + 2*(‖w‖^2)^2 := by
  rw [(factor_energy 1 (fun _ => w) 2 w (by norm_num)).2]
  simp [two_mul]

end Tests.FactorEnergyCanary

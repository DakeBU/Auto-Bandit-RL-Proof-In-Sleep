import BanditRLProof.RL.ScorePerturbation

open Set Matrix BanditRLProof.OFUL
open scoped Matrix.Norms.Frobenius
open BanditRLProof.RL.Covering

namespace Tests.ScorePerturbationCanary

theorem zero_coefficient {d : ℕ} (x w w' : EuclideanSpace ℝ (Fin d)) (u : ℝ)
    (hx : ‖x‖ ≤ 1) (V W : Matrix (Fin d) (Fin d) ℝ)
    (hV : (V - Matrix.scalar (Fin d) 1).PosSemidef)
    (hW : (W - Matrix.scalar (Fin d) 1).PosSemidef) :
    |(u + linearValue w x) - (u + linearValue w' x)| ≤ ‖w - w'‖ := by
  simpa [optimisticScore] using (score_perturbation x w w' u 0 0 0 1 V W hx one_pos
    ⟨le_rfl,le_rfl⟩ ⟨le_rfl,le_rfl⟩ hV hW).2

theorem root_at_zero {x : ℝ} (h : 0 ≤ x) :
    |Real.sqrt 0 - Real.sqrt x| ≤ Real.sqrt |0 - x| :=
  root_gap le_rfl h

end Tests.ScorePerturbationCanary

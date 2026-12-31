import BanditRLProof.OnlineEnsembleSupport

namespace Tests.OnlineEnsembleSupportCanary

open Finset BanditRL.OnlineConvex BanditRL.OnlineEnsemble
open scoped NNReal

local notation "KinkLoss" => (fun z : ℝ => ((|z| : ℝ) : EReal))

theorem kink_finite : ∀ z, ∃ a : ℝ, KinkLoss z = (a : EReal) := by
  exact fun z => ⟨|z|, rfl⟩

theorem kink_left : (-1 : ℝ) ∈ SourceSubdifferential KinkLoss 0 := by
  intro z
  change (↑|(0:ℝ)| : EReal) + ↑(inner ℝ (-1:ℝ) (z - 0)) ≤ ↑|z|
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  simpa [show ∀ a b : ℝ, inner ℝ a b = a * b from fun a b => RCLike.inner_apply' a b] using neg_le_abs z

theorem kink_lipschitz : SourceLipschitzOn KinkLoss Set.univ 1 := by
  refine ⟨fun z _ => kink_finite z, ?_⟩
  intro x _ y _
  simpa [Real.norm_eq_abs] using abs_abs_sub_abs_le_abs_sub x y

theorem kink_gap :
    (KinkLoss 0).toReal - (KinkLoss (-1)).toReal ≤ inner ℝ (-1:ℝ) (0 - (-1:ℝ)) :=
  ensemble_gap kink_finite kink_left (-1)

theorem kink_norm : ‖(-1:ℝ)‖ ≤ (1:ℝ≥0) :=
  ensemble_norm kink_lipschitz kink_left

theorem kink_price : |inner ℝ (-1:ℝ) 2| ≤ (↑(1:ℝ≥0) : ℝ) * 2 :=
  ensemble_price kink_lipschitz kink_left (by norm_num)

theorem kink_strict :
    (KinkLoss 0).toReal - (KinkLoss 1).toReal < inner ℝ (-1:ℝ) (0 - (1:ℝ)) := by
  norm_num [show ∀ a b : ℝ, inner ℝ a b = a * b from fun a b => RCLike.inner_apply' a b]

theorem kink_constant (T : ℕ) :
    (∑ _t ∈ range T, ((KinkLoss 0).toReal - (KinkLoss 1).toReal)) ≤
      ∑ _t ∈ range T, inner ℝ (-1:ℝ) (0 - (1:ℝ)) :=
  ensemble_linear (fun _ => KinkLoss) (fun _ => 0) (fun _ => -1) 1
    (fun _ _ => kink_finite) (fun _ _ => kink_left)

end Tests.OnlineEnsembleSupportCanary

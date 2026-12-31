import BanditRLProof.OnlineProjectedAdvice

namespace Tests.OnlineProjectedAdviceCanary

open Finset BanditRL.OnlineConvex BanditRL.OnlineGradientDescent BanditRL.OnlineGamma BanditRL.OnlineEntropy BanditRL.OnlineEnsemble
open scoped NNReal

local notation "OneDirection" => (fun _ : ℕ => (1:ℝ))
local notation "OnePath" => (fun t : ℕ => -(t:ℝ))

theorem advice_unit_domain : ∃ V : Domain ℝ, V.carrier = Metric.closedBall 0 1 :=
  ⟨⟨Metric.closedBall 0 1,⟨0,Metric.mem_closedBall_self zero_le_one⟩,
    Metric.isClosed_closedBall,convex_closedBall _ _⟩,rfl⟩

theorem advice_clip {V : Domain ℝ} (hv : V.carrier = Metric.closedBall 0 1) :
    project V (-2) = -1 := by
  apply project_eq_of_variational
  · rw [hv,Metric.mem_closedBall,dist_zero_right]
    norm_num
  · intro w hw
    rw [hv,Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] at hw
    rw [show ∀ a b : ℝ, inner ℝ a b = a * b from fun a b => RCLike.inner_apply' a b]
    linarith only [(abs_le.mp hw).1]

theorem advice_path {V : Domain ℝ} (hv : V.carrier = Metric.closedBall 0 1) :
    projectedAdvice V 1 OneDirection OnePath 1 := by
  refine ⟨by simp,?_⟩
  intro t ht
  have : t = 0 := by omega
  subst t
  norm_num
  symm
  apply project_eq_of_variational
  · rw [hv,Metric.mem_closedBall,dist_zero_right]
    norm_num
  · intro w _
    simp

theorem advice_after_one {V : Domain ℝ} (hv : V.carrier = Metric.closedBall 0 1) :
    iterate V 1 (fun _ z => inner ℝ (1:ℝ) z) 0 1 = -1 := by
  simpa using (advice_iterate (advice_path hv) 1 le_rfl).symm

theorem advice_terminal {V : Domain ℝ} (hv : V.carrier = Metric.closedBall 0 1) :
    ‖OnePath 1‖ ≤ (1:ℝ) :=
  advice_feasible (advice_path hv) zero_le_one hv 1 le_rfl

theorem advice_boundary :
    (∑ t ∈ range 1, inner ℝ (OneDirection t) (OnePath t - (-1))) ≤ (1:ℝ) := by
  obtain ⟨V,hv⟩ := advice_unit_domain
  have h := advice_bound (T := 1) (D := 1) (L := 1) (g := OneDirection) (y := OnePath)
    (by norm_num) (by norm_num) (by norm_num) hv (by simpa using advice_path hv)
    (fun _ _ => by norm_num) (-1) (by norm_num)
  exact h.trans_eq (by norm_num)

theorem advice_empty (V : Domain ℝ) : projectedAdvice V (-2) OneDirection OnePath 0 := by
  exact ⟨by simp, fun _ ht => False.elim (Nat.not_lt_zero _ ht)⟩

end Tests.OnlineProjectedAdviceCanary

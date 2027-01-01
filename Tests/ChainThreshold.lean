import BanditRLProof.RL.ChainThreshold
import Tests.ChainLogBudget
import Tests.ChainOrderTest
import Mathlib.Tactic

open Real
noncomputable section
namespace Tests.ChainThresholdCanary

open BanditRLProof.PolicyGradient Tests.ChainLogBudgetCanary Tests.ChainOrderTestCanary

theorem sixth_cost :
    (((3*6+2:ℕ):ℝ) * Real.log (2*((4097:ℕ):ℝ))) ≤ (3*((4097:ℕ):ℝ)/4)*Real.log 3 :=
  chain_order_cost 4097 (by decide) 6 sixth_order

theorem sixth_power :
    (2*((4097:ℕ):ℝ))^(3*6+2:ℕ) / 3^(4097:ℕ) ≤ (1/3:ℝ)^(((4097:ℕ):ℝ)/4) :=
  chain_cost_exponential 4097 (by decide) 6 sixth_order

theorem sixth_decay :
    ((((4097:ℕ):ℝ)+1)^2 / 3^(4097:ℕ)) * (4*(((4097:ℕ):ℝ)+1)*((6:ℕ):ℝ))^(6:ℕ) ≤
      (1/3:ℝ)^(((4097:ℕ):ℝ)/4) :=
  chain_threshold_decay 4097 (by decide) 6 sixth_order

theorem order_zero_decay :
    ((((4097:ℕ):ℝ)+1)^2 / 3^(4097:ℕ)) * (4*(((4097:ℕ):ℝ)+1)*((0:ℕ):ℝ))^(0:ℕ) ≤
      (1/3:ℝ)^(((4097:ℕ):ℝ)/4) :=
  chain_threshold_decay 4097 (by decide) 0 zero_eligible

end Tests.ChainThresholdCanary

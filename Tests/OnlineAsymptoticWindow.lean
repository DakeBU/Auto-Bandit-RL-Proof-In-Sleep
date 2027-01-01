import BanditRLProof.OnlineAsymptoticWindow
import Mathlib.Tactic

open Filter BanditRL.OnlineLinearization BanditRL.OnlineCombine
open scoped Topology
noncomputable section
namespace Tests.OnlineAsymptoticWindowCanary

open BanditRL.OnlineLower

theorem unit_rate :
    Tendsto (fun n : ℕ => 2*biasLevel n 1 1 1/Real.log n) atTop (𝓝 1) :=
  window_rate 1 1 (by norm_num) (by norm_num) (fun _ => 1) 1 1
    (by norm_num) (by intro n; exact ⟨le_rfl,le_rfl⟩)

theorem varying_window :
    Tendsto (fun n : ℕ => 2*biasLevel n 1 2 (if n % 4 = 0 then 1 else 4)/Real.sqrt n)
      atTop (𝓝 0) :=
  window_relative 1 2 (by norm_num) (by norm_num) (fun n => if n % 4 = 0 then 1 else 4)
    1 4 (by norm_num) (by intro n; dsimp only; split <;> norm_num)

theorem odd_allowed_window :
    ∀ᶠ n : ℕ in atTop, Odd n → 1 ≤ biasLevel n 1 1 1 := by
  filter_upwards [eventually_window 1 1 (by norm_num) (by norm_num) (fun _ => 1) 1 1
    (by norm_num) (by intro n; exact ⟨le_rfl,le_rfl⟩)] with n h
  exact fun _ => h.1

end Tests.OnlineAsymptoticWindowCanary

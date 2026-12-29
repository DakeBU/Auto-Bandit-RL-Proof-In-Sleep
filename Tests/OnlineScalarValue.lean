import BanditRLProof.OnlineScalarValue
import Tests.OnlineAsymptoticWindow
import Tests.OnlineScalarCeilings
import Mathlib.Tactic

open Filter BanditRL.OnlineLinearization BanditRL.OnlineCombine
open scoped Topology
noncomputable section
namespace Tests.OnlineScalarValueCanary

open BanditRL.OnlineLower Tests.OnlineAsymptoticWindowCanary Tests.OnlineScalarCeilingsCanary

theorem eventual_order :
    ∀ᶠ n : ℕ in atTop, Even n → unconstrainedRate n 1 1 1 ≤ tunedRate n 1 1 1 := by
  filter_upwards [eventually_sandwich 1 1 (by norm_num) (by norm_num) (fun _ => 1) 1 1
    (by norm_num) (by intro n; exact ⟨le_rfl,le_rfl⟩)] with n h
  exact fun he => (h he).1.trans (h he).2

theorem value_unit :
    Tendsto (fun m : ℕ => scalarValue (2*m) 1 1 1 /
      Real.sqrt (((2*m : ℕ) : ℝ)*Real.log (2*m : ℕ))) atTop (𝓝 1) := by
  simpa using scalar_value_limit 1 1 (by norm_num) (by norm_num) (fun _ => 1) 1 1
    (by norm_num) (by intro n; exact ⟨le_rfl,le_rfl⟩)

theorem oscillating_even :
    Tendsto (fun m : ℕ => scalarValue (2*m) 1 2 (if (2*m) % 4 = 0 then 1 else 4) /
      comparisonScale (2*m) 1 2 (if (2*m) % 4 = 0 then 1 else 4))
      atTop (𝓝 (Real.sqrt 2)) :=
  scalar_value_rescaled 1 2 (by norm_num) (by norm_num) (fun n => if n % 4 = 0 then 1 else 4)
    1 4 (by norm_num) (by intro n; dsimp only; split <;> norm_num)

end Tests.OnlineScalarValueCanary

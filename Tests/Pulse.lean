import BanditRLProof.RL.Pulse
open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL
open BanditRLProof.DiscountedRL.Countdown BanditRLProof.DiscountedRL.FittedControl
open BanditRLProof.FixedRegression (Batch)
noncomputable section
open BanditRLProof.DiscountedRL.Pulse
namespace Tests.PulseCanary

theorem top_target :
    backup step gain (99/100) (table 999) (initial,true) = 19703/200 := by
  rw [moving_backup _ _ (by decide),if_pos (by decide)]

theorem last_update :
    table 1000 (initial,true) - backup step gain (99/100) (table 999) (initial,true) =
      -(3/200) := by
  rw [top_target]
  norm_num [table,waitAt,initial]

theorem top_order :
    table 1000 (initial,true) < table 1000 (initial,false) ∧
    table 1001 (initial,false) < table 1001 (initial,true) := by
  norm_num [table,waitAt,initial]

theorem repeated (n : ℕ) :
    fits (99/100) family (batch (fun _ : Fin n => (0,true))) table ∧
    inherent step gain (99/100) logging family ≤ 3/15340000 :=
  ⟨empirical_path.2 n _,residual.2⟩
end Tests.PulseCanary

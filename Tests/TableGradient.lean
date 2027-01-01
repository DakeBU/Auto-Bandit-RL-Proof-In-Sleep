import BanditRLProof.RL.TableGradient
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.TableGradientCanary

open BanditRLProof.PolicyGradient

def readEntry (v : Unit → Bool → ℝ) : ℝ := v () true

theorem selected :
    tableGradient readEntry 0 () true = 1 := by
  simp [tableGradient,readEntry,logitUnit]

theorem distinct :
    tableGradient readEntry 0 () false = 0 := by
  simp [tableGradient,readEntry,logitUnit]

theorem constant_entry (s a : Bool) :
    tableGradient (fun _ => 3) (0 : Bool → Bool → ℝ) s a = 0 := by
  simp [tableGradient]

theorem reverse_index :
    (∑ s, ∑ a, ((if s then (2:ℝ) else -3) + (if a then 1 else 0)) •
      logitUnit (S := Bool) (A := Bool) s a) false true = -2 := by
  norm_num [Fintype.sum_bool,logitUnit]

theorem unit_domain (x : ℝ) :
    tableGradient (fun v : Unit → Unit → ℝ => v () ()) (fun _ _ => x) () () = 1 := by
  simpa [tableGradient,logitUnit] using ((hasDerivAt_id' (0:ℝ)).const_add x).deriv

end Tests.TableGradientCanary

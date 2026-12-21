import BanditRLProof.OnlineGroupedNorm
open Finset
noncomputable section
open BanditRL.OnlineLearning.GroupNorm
namespace Tests.OnlineGroupedNormCanary

theorem scalar_law : normLaw (fun x : ℝ => |x|) := skew_failure.1

theorem grouped_violation :
    ¬ normLaw (grouped (fun x : ℝ => |x|) skewSize) := by
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := skew_failure
  exact h

theorem equal_size (q : (Bool → ℝ) → ℝ) (hq : normLaw q) (hs : absoluteSymmetry q) :
    q (fun i => if i then -1 else 1) = q (fun _ => 1) := by
  apply le_antisymm <;> apply coordinate_mono hq hs <;>
    intro i <;> cases i <;> norm_num

end Tests.OnlineGroupedNormCanary

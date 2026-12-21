import BanditRLProof.OnlineOrthantGap

open BanditRL.OnlineBregman
open BanditRL.OnlineEntropy.KLBoundary (entropy)
open BanditRL.OnlineConvex

namespace Tests.OnlineOrthantGapCanary

theorem zero_dimension :
    interior {x : Fin 0 → ℝ | ∀ i, 0 ≤ x i} = Set.univ := by
  rw [nonnegative_interior]
  ext x
  simp

theorem unequal_mass :
    divergence entropy (fun _ : Fin 1 => 0) (fun _ => 2) = 2 := by
  have h := (orthant_gap.1 1).2.2.2 (fun _ => 0) (by intro i; exact le_rfl)
    (fun _ => 2) (by rw [nonnegative_interior]; intro i; norm_num)
  simpa using h

end Tests.OnlineOrthantGapCanary

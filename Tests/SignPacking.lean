import BanditRLProof.RL.SignPacking
open Matrix Finset
noncomputable section
open BanditRLProof.LinearTree
namespace Tests.SignPackingCanary

theorem zero_dim (u v : Fin 0 → Bool) : overlap u v = 0 := by
  simp [overlap]

theorem opposite : direction (fun _ : Fin 1 => true) ⬝ᵥ
    direction (fun _ : Fin 1 => false) = -1 := by
  norm_num [direction_dot, overlap, signBit]

theorem orthogonal : direction (fun _ : Fin 2 => true) ⬝ᵥ
    direction (fun i : Fin 2 => decide (i = 0)) = 0 := by
  norm_num [direction_dot, overlap, Fin.sum_univ_two, signBit]

end Tests.SignPackingCanary

import BanditRLProof.OnlineSignCube
import Mathlib.Tactic

open Finset BanditRL.OnlineBetting
noncomputable section
namespace Tests.OnlineSignCubeCanary

open BanditRL.OnlineLower

theorem split_empty (f : (Fin 1 → Bool) → ℝ) :
    cubeMean 1 f = cubeMean 0 (fun w =>
      (f (Fin.insertNth (α := fun _ => Bool) 0 true w) +
        f (Fin.insertNth (α := fun _ => Bool) 0 false w)) / 2) :=
  cube_split 0 0 f

theorem split_middle (f : (Fin 3 → Bool) → ℝ) :
    cubeMean 3 f = cubeMean 2 (fun w =>
      (f (Fin.insertNth (α := fun _ => Bool) 1 true w) +
        f (Fin.insertNth (α := fun _ => Bool) 1 false w)) / 2) :=
  cube_split 2 1 f

end Tests.OnlineSignCubeCanary

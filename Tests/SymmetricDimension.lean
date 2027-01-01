import BanditRLProof.RL.SymmetricDimension

open Matrix
open BanditRLProof.RL.Covering

namespace Tests.SymmetricDimensionCanary

theorem no_coordinates :
    Module.finrank ℝ ↥(selfAdjoint.submodule ℝ (Matrix (Fin 0) (Fin 0) ℝ)) = 0 :=
  symmetric_dimension 0

theorem off_diagonal_once :
    Module.finrank ℝ ↥(selfAdjoint.submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ)) = 6 :=
  symmetric_dimension 3

end Tests.SymmetricDimensionCanary

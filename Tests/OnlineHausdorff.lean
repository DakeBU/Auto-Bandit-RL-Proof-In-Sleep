import BanditRLProof.OnlineHausdorff

open Set
open BanditRL.OnlineConvex

namespace Tests.OnlineHausdorffCanary

theorem separate_real : ∃ U V : Set ℝ, IsOpen U ∧ IsOpen V ∧
    (0:ℝ) ∈ U ∧ (1:ℝ) ∈ V ∧ U ∩ V = ∅ :=
  (separation_open ℝ).mp inferInstance 0 1 zero_ne_one

theorem zero_dimension :
    T2Space (EuclideanSpace ℝ (Fin 0)) :=
  (separation_open _).mpr (euclidean_open 0)

end Tests.OnlineHausdorffCanary

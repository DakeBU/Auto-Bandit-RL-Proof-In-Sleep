import BanditRLProof.OnlineProximalGeometry
import Tests.OnlineProximalCost
import Tests.OnlineProximalMinimum
import Tests.OnlineProximalOperator

namespace Tests.OnlineProximalGeometryCanary

open Set BanditRL.OnlineConvex
open Tests.OnlineProximalCostCanary
open Tests.OnlineProximalMinimumCanary
open Tests.OnlineProximalOperatorCanary

theorem projection_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V : BanditRL.OnlineGradientDescent.Domain E) (v : E) :
    prox (extendedIndicator V.carrier) 1 v = BanditRL.OnlineGradientDescent.project V v :=
  prox_indicator V (η := 1) (by norm_num) v

theorem projection_double {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (V : BanditRL.OnlineGradientDescent.Domain E) (v : E) :
    prox (extendedIndicator V.carrier) 2 v = BanditRL.OnlineGradientDescent.project V v :=
  prox_indicator V (η := 2) (by norm_num) v

theorem firm_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → EReal) (hf : SourceProper f)
    (hc : SourceClosed f) (hv : IsConvexExtended f) (v : E) (w : E) :
    ‖prox f 1 v - prox f 1 w‖^2 ≤ inner ℝ (prox f 1 v - prox f 1 w) (v-w) :=
  prox_firm f hf hc hv (η := 1) (by norm_num) v w

theorem firm_double {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → EReal) (hf : SourceProper f)
    (hc : SourceClosed f) (hv : IsConvexExtended f) (v : E) (w : E) :
    ‖prox f 2 v - prox f 2 w‖^2 ≤ inner ℝ (prox f 2 v - prox f 2 w) (v-w) :=
  prox_firm f hf hc hv (η := 2) (by norm_num) v w

theorem lipschitz_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → EReal) (hf : SourceProper f)
    (hc : SourceClosed f) (hv : IsConvexExtended f) (v : E) (w : E) :
    ‖prox f 1 v - prox f 1 w‖ ≤ ‖v-w‖ :=
  prox_lipschitz f hf hc hv (η := 1) (by norm_num) v w

theorem lipschitz_double {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → EReal) (hf : SourceProper f)
    (hc : SourceClosed f) (hv : IsConvexExtended f) (v : E) (w : E) :
    ‖prox f 2 v - prox f 2 w‖ ≤ ‖v-w‖ :=
  prox_lipschitz f hf hc hv (η := 2) (by norm_num) v w

theorem fixed_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → EReal) (hf : SourceProper f)
    (hc : SourceClosed f) (hv : IsConvexExtended f) (v : E) :
    prox f 1 v = v ↔ ∀ z, f v ≤ f z :=
  prox_fixed f hf hc hv (η := 1) (by norm_num) v

theorem fixed_double {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → EReal) (hf : SourceProper f)
    (hc : SourceClosed f) (hv : IsConvexExtended f) (v : E) :
    prox f 2 v = v ↔ ∀ z, f v ≤ f z :=
  prox_fixed f hf hc hv (η := 2) (by norm_num) v

end Tests.OnlineProximalGeometryCanary

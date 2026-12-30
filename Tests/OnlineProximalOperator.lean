import BanditRLProof.OnlineProximalOperator
import Tests.OnlineProximalCost
import Tests.OnlineProximalMinimum

namespace Tests.OnlineProximalOperatorCanary

open Set BanditRL.OnlineConvex
open Tests.OnlineProximalCostCanary
open Tests.OnlineProximalMinimumCanary

theorem point_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → EReal) (hf : SourceProper f)
    (hc : SourceClosed f) (hv : IsConvexExtended f) (v : E) (p : E) :
    p = prox f 1 v ↔ ∀ z, proxCost f 1 v p ≤ proxCost f 1 v z :=
  prox_spec f hf hc hv (η := 1) (by norm_num) v p

theorem point_double {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → EReal) (hf : SourceProper f)
    (hc : SourceClosed f) (hv : IsConvexExtended f) (v : E) (p : E) :
    p = prox f 2 v ↔ ∀ z, proxCost f 2 v p ≤ proxCost f 2 v z :=
  prox_spec f hf hc hv (η := 2) (by norm_num) v p

theorem unscaled_origin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → EReal) (hf : SourceProper f)
    (hc : SourceClosed f) (hv : IsConvexExtended f) :
    {p | ∀ z, f p + ((‖p-0‖^2 / 2 : ℝ) : EReal) ≤ f z + ((‖z-0‖^2 / 2 : ℝ) : EReal)} =
      {prox f 1 0} :=
  equation_7_8 f hf hc hv (0 : E)

theorem unscaled_line (f : ℝ → EReal) (hf : SourceProper f)
    (hc : SourceClosed f) (hv : IsConvexExtended f) (v : ℝ) :
    {p | ∀ z, f p + ((‖p-v‖^2 / 2 : ℝ) : EReal) ≤ f z + ((‖z-v‖^2 / 2 : ℝ) : EReal)} =
      {prox f 1 v} :=
  equation_7_8 f hf hc hv v

theorem descent_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → EReal) (hf : SourceProper f)
    (hc : SourceClosed f) (hv : IsConvexExtended f) (v : E) :
    prox f 1 v ∈ effectiveDomain f ∧ f (prox f 1 v) ≤ f v :=
  prox_descent f hf hc hv (η := 1) (by norm_num) v

theorem descent_double {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → EReal) (hf : SourceProper f)
    (hc : SourceClosed f) (hv : IsConvexExtended f) (v : E) :
    prox f 2 v ∈ effectiveDomain f ∧ f (prox f 2 v) ≤ f v :=
  prox_descent f hf hc hv (η := 2) (by norm_num) v

theorem implicit_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → EReal) (hf : SourceProper f)
    (hc : SourceClosed f) (hv : IsConvexExtended f) (v : E) (p : E) :
    p = prox f 1 v ↔ ∃ g ∈ SourceSubdifferential f p, p = v - (1 : ℝ) • g :=
  prox_implicit f hf hc hv (η := 1) (by norm_num) v p

theorem implicit_double {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → EReal) (hf : SourceProper f)
    (hc : SourceClosed f) (hv : IsConvexExtended f) (v : E) (p : E) :
    p = prox f 2 v ↔ ∃ g ∈ SourceSubdifferential f p, p = v - (2 : ℝ) • g :=
  prox_implicit f hf hc hv (η := 2) (by norm_num) v p

end Tests.OnlineProximalOperatorCanary

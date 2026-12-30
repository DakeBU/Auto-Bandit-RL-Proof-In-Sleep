import BanditRLProof.OnlineProximalCost

namespace Tests.OnlineProximalCostCanary

open Set BanditRL.OnlineConvex

theorem finite_unit {E : Type*} [NormedAddCommGroup E] (f : E → EReal) (hf : SourceProper f)
    (v x : E) (hx : x ∈ effectiveDomain f) :
    proxCost f 1 v x = ((1 * (f x).toReal + ‖x-v‖^2 / 2 : ℝ) : EReal) :=
  prox_finite f hf 1 v x hx

theorem finite_double {E : Type*} [NormedAddCommGroup E] (f : E → EReal) (hf : SourceProper f)
    (v x : E) (hx : x ∈ effectiveDomain f) :
    proxCost f 2 v x = ((2 * (f x).toReal + ‖x-v‖^2 / 2 : ℝ) : EReal) :=
  prox_finite f hf 2 v x hx

theorem proper_unit {E : Type*} [NormedAddCommGroup E] (f : E → EReal) (hf : SourceProper f)
    (v : E) :
    SourceProper (proxCost f 1 v) ∧ effectiveDomain (proxCost f 1 v) = effectiveDomain f :=
  prox_domain f hf (η := 1) (by norm_num) v

theorem proper_double {E : Type*} [NormedAddCommGroup E] (f : E → EReal) (hf : SourceProper f)
    (v : E) :
    SourceProper (proxCost f 2 v) ∧ effectiveDomain (proxCost f 2 v) = effectiveDomain f :=
  prox_domain f hf (η := 2) (by norm_num) v

theorem closed_unit {E : Type*} [NormedAddCommGroup E] (f : E → EReal) (hf : SourceProper f)
    (hc : SourceClosed f) (v : E) :
    SourceClosed (proxCost f 1 v) :=
  prox_closed f hf hc (η := 1) (by norm_num) v

theorem closed_double {E : Type*} [NormedAddCommGroup E] (f : E → EReal) (hf : SourceProper f)
    (hc : SourceClosed f) (v : E) :
    SourceClosed (proxCost f 2 v) :=
  prox_closed f hf hc (η := 2) (by norm_num) v

theorem shape_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (hf : SourceProper f) (hv : IsConvexExtended f) (v : E) :
    IsConvexExtended (proxCost f 1 v) ∧ curvature (proxCost f 1 v) (effectiveDomain f) 1 :=
  prox_shape f hf hv (η := 1) (by norm_num) v

theorem shape_double {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (hf : SourceProper f) (hv : IsConvexExtended f) (v : E) :
    IsConvexExtended (proxCost f 2 v) ∧ curvature (proxCost f 2 v) (effectiveDomain f) 1 :=
  prox_shape f hf hv (η := 2) (by norm_num) v

end Tests.OnlineProximalCostCanary

import BanditRLProof.OnlineProximalMinimum
import Tests.OnlineProximalCost

namespace Tests.OnlineProximalMinimumCanary

open Set BanditRL.OnlineConvex
open Tests.OnlineProximalCostCanary

theorem contact_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → EReal) (hf : SourceProper f)
    (hv : IsConvexExtended f) (v : E) :
    ∃ p ∈ effectiveDomain f, ∃ g : E →L[ℝ] ℝ, ∀ z ∈ effectiveDomain f,
      proxCost f 1 v p + (g (z-p) : EReal) ≤ proxCost f 1 v z :=
  prox_contact f hf hv (η := 1) (by norm_num) v

theorem contact_double {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → EReal) (hf : SourceProper f)
    (hv : IsConvexExtended f) (v : E) :
    ∃ p ∈ effectiveDomain f, ∃ g : E →L[ℝ] ℝ, ∀ z ∈ effectiveDomain f,
      proxCost f 2 v p + (g (z-p) : EReal) ≤ proxCost f 2 v z :=
  prox_contact f hf hv (η := 2) (by norm_num) v

theorem attained_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → EReal) (hf : SourceProper f)
    (hc : SourceClosed f) (hv : IsConvexExtended f) (v : E) :
    ∃! p, ∀ z, proxCost f 1 v p ≤ proxCost f 1 v z :=
  prox_attained f hf hc hv (η := 1) (by norm_num) v

theorem attained_double {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → EReal) (hf : SourceProper f)
    (hc : SourceClosed f) (hv : IsConvexExtended f) (v : E) :
    ∃! p, ∀ z, proxCost f 2 v p ≤ proxCost f 2 v z :=
  prox_attained f hf hc hv (η := 2) (by norm_num) v

theorem growth_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (hf : SourceProper f) (hv : IsConvexExtended f) (v : E)
    (p : E) (hm : ∀ z, proxCost f 1 v p ≤ proxCost f 1 v z) :
    p ∈ effectiveDomain f ∧ ∀ z ∈ effectiveDomain f,
      1 * (f p).toReal + ‖p-v‖^2 / 2 + ‖z-p‖^2 / 2 ≤ 1 * (f z).toReal + ‖z-v‖^2 / 2 :=
  prox_growth f hf hv (η := 1) (by norm_num) v p hm

theorem growth_double {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (hf : SourceProper f) (hv : IsConvexExtended f) (v : E)
    (p : E) (hm : ∀ z, proxCost f 2 v p ≤ proxCost f 2 v z) :
    p ∈ effectiveDomain f ∧ ∀ z ∈ effectiveDomain f,
      2 * (f p).toReal + ‖p-v‖^2 / 2 + ‖z-p‖^2 / 2 ≤ 2 * (f z).toReal + ‖z-v‖^2 / 2 :=
  prox_growth f hf hv (η := 2) (by norm_num) v p hm

theorem support_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (hf : SourceProper f) (hv : IsConvexExtended f) (v : E) (p : E) :
    (∀ z, proxCost f 1 v p ≤ proxCost f 1 v z) ↔ (1 : ℝ)⁻¹ • (v-p) ∈ SourceSubdifferential f p :=
  prox_optimality f hf hv (η := 1) (by norm_num) v p

theorem support_double {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (hf : SourceProper f) (hv : IsConvexExtended f) (v : E) (p : E) :
    (∀ z, proxCost f 2 v p ≤ proxCost f 2 v z) ↔ (2 : ℝ)⁻¹ • (v-p) ∈ SourceSubdifferential f p :=
  prox_optimality f hf hv (η := 2) (by norm_num) v p

end Tests.OnlineProximalMinimumCanary

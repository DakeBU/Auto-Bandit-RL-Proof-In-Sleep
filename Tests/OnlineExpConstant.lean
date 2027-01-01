import BanditRLProof.OnlineExpConstant

namespace Tests.OnlineExpConstantCanary

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open BanditRL.OnlineLearning.ExpConcavity

theorem verify_exp_weight_injective_infinite {a : ℝ} (ha : 0 < a) {s : EReal} (hs : s ≠ ⊥) (h : expWeight a s = 0) :
    s = ⊤ :=
  exp_weight_injective ha hs top_ne_bot (h.trans (exp_weight_top a).symm)

theorem verify_exp_weight_injective_real {a : ℝ} (ha : 0 < a) {s t : ℝ}
    (h : expWeight a (s : EReal) = expWeight a (t : EReal)) :
    s = t := EReal.coe_injective
  (exp_weight_injective ha (EReal.coe_ne_bot _) (EReal.coe_ne_bot _) h)

theorem verify_global_concave_nonneg_origin {E : Type*} [AddCommGroup E] [Module ℝ E]
    {g : E → ℝ} (hg : ConcaveOn ℝ Set.univ g) (hn : ∀ x, 0 ≤ g x) (x : E) :
    g x = g 0 := global_concave_nonneg hg hn x 0

theorem verify_global_concave_nonneg_equal {E : Type*} [AddCommGroup E] [Module ℝ E]
    {g : E → ℝ} (hg : ConcaveOn ℝ Set.univ g) (hn : ∀ x, 0 ≤ g x) :
    g = fun _ => g 0 :=
  funext fun x => global_concave_nonneg hg hn x 0

theorem verify_global_exp_constant_top {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a : ℝ} {f : E → EReal} (hf : IsExpConcaveOn Set.univ a f)
    {x : E} (hx : f x = ⊤) (y : E) : f y = ⊤ :=
  (global_exp_constant hf y x).trans hx

theorem verify_global_exp_constant_finite {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a : ℝ} {f : E → EReal} (hf : IsExpConcaveOn Set.univ a f)
    {x : E} {c : ℝ} (hx : f x = (c : EReal)) (y : E) : f y = (c : EReal) :=
  (global_exp_constant hf y x).trans hx

theorem verify_global_exp_cases_one_finite {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a : ℝ} {f : E → EReal} (hf : IsExpConcaveOn Set.univ a f)
    {x : E} (hx : f x ≠ ⊤) : ∃ c : ℝ, ∀ y, f y = (c : EReal) :=
  (global_exp_cases hf).resolve_left (fun h => hx (h x))

theorem verify_global_exp_cases_no_real {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a : ℝ} {f : E → EReal} (hf : IsExpConcaveOn Set.univ a f)
    (h : ¬ ∃ c : ℝ, ∀ x, f x = (c : EReal)) : ∀ x, f x = ⊤ :=
  (global_exp_cases hf).resolve_right h

end Tests.OnlineExpConstantCanary

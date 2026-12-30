import BanditRLProof.OnlineExpConcavityRules

namespace Tests.OnlineExpConcavityRulesCanary

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open BanditRL.OnlineLearning.ExpConcavity

theorem verify_exp_weight_power_half (z : EReal) : expWeight 1 z = expWeight 2 z ^ ((1:ℝ)/2) :=
  exp_weight_power (by norm_num : (0:ℝ) < 2) (by norm_num : (0:ℝ) < 1) z

theorem verify_exp_weight_power_third (z : EReal) : expWeight 1 z = expWeight 3 z ^ ((1:ℝ)/3) :=
  exp_weight_power (by norm_num : (0:ℝ) < 3) (by norm_num : (0:ℝ) < 1) z

theorem verify_exp_concave_smaller_line {a b : ℝ} {V : Set ℝ} {f : ℝ → EReal}
    (hf : IsExpConcaveOn V a f) (hb : 0 < b) (hba : b < a) : IsExpConcaveOn V b f :=
  @exp_concave_smaller ℝ _ _ a b V f hf hb hba

theorem verify_exp_concave_smaller_plane {a b : ℝ} {V : Set (EuclideanSpace ℝ (Fin 2))} {f : (EuclideanSpace ℝ (Fin 2)) → EReal}
    (hf : IsExpConcaveOn V a f) (hb : 0 < b) (hba : b < a) : IsExpConcaveOn V b f :=
  @exp_concave_smaller (EuclideanSpace ℝ (Fin 2)) _ _ a b V f hf hb hba

theorem verify_exp_concave_affine_line {a : ℝ} {V : Set (EuclideanSpace ℝ (Fin 2))} {f : (EuclideanSpace ℝ (Fin 2)) → EReal}
    (hf : IsExpConcaveOn V a f) (g : ℝ →ᵃ[ℝ] (EuclideanSpace ℝ (Fin 2))) : IsExpConcaveOn (g ⁻¹' V) a (f ∘ g) :=
  @exp_concave_affine ℝ (EuclideanSpace ℝ (Fin 2)) _ _ _ _ a V f hf g

theorem verify_exp_concave_affine_plane {a : ℝ} {V : Set ℝ} {f : ℝ → EReal}
    (hf : IsExpConcaveOn V a f) (g : (EuclideanSpace ℝ (Fin 2)) →ᵃ[ℝ] ℝ) : IsExpConcaveOn (g ⁻¹' V) a (f ∘ g) :=
  @exp_concave_affine (EuclideanSpace ℝ (Fin 2)) ℝ _ _ _ _ a V f hf g

theorem verify_exp_concave_linear_shift_line {a : ℝ} {V : Set (EuclideanSpace ℝ (Fin 2))} {f : (EuclideanSpace ℝ (Fin 2)) → EReal}
    (hf : IsExpConcaveOn V a f) (A : ℝ →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2))) (u : (EuclideanSpace ℝ (Fin 2))) :
    IsExpConcaveOn {x | A x + u ∈ V} a (fun x => f (A x + u)) :=
  @exp_concave_linear_shift ℝ (EuclideanSpace ℝ (Fin 2)) _ _ _ _ a V f hf A u

theorem verify_exp_concave_linear_shift_plane {a : ℝ} {V : Set ℝ} {f : ℝ → EReal}
    (hf : IsExpConcaveOn V a f) (A : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] ℝ) (u : ℝ) :
    IsExpConcaveOn {x | A x + u ∈ V} a (fun x => f (A x + u)) :=
  @exp_concave_linear_shift (EuclideanSpace ℝ (Fin 2)) ℝ _ _ _ _ a V f hf A u

end Tests.OnlineExpConcavityRulesCanary

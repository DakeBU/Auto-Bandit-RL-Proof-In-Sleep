import BanditRLProof.OnlineBoxResponse
import Tests.OnlineBoxPath
import Mathlib.Tactic

open Set Finset BanditRL BanditRL.OnlineConvex BanditRL.OnlineSubgradientPolicy
open scoped InnerProductSpace
noncomputable section
namespace Tests.OnlineBoxResponseCanary

open BanditRL.OnlineAdaGrad Tests.OnlineBoxPathCanary

def constantCosts (_ : ℕ) (_ : Line) : EReal := ((3:ℝ) : EReal)

theorem zero_support (x : Line) : 0 ∈ SourceSubdifferential (constantCosts 0) x := by
  intro v
  simp [constantCosts]

theorem everywhere (T : ℕ) : ∀ t < T, SourceProper (constantCosts t) ∧
    ∀ z : Line, (∀ i, z i ∈ Icc (low i) (high i)) →
      (SourceSubdifferential (constantCosts t) z).Nonempty := by
  intro t _
  exact ⟨⟨fun _ => EReal.coe_ne_bot _,0,3,rfl⟩,fun z _ => ⟨0,zero_support z⟩⟩

theorem legal_choice (T : ℕ) :
    let g := boxResponse low high (level (1/2)) constantCosts canonicalPolicy
    ∀ t < T, g t ∈ SourceSubdifferential (constantCosts t) (boxPath low high (level (1/2)) g t) :=
  canonical_box_legal low high _ midpoint constantCosts T (everywhere T)

theorem observed_before_update (p : SupportPolicy (E := Line)) :
    boxResponse low high (level (1/2)) constantCosts p 0 =
    p 0 (fun _ => constantCosts 0) (fun _ => level (1/2)) (constantCosts 0) := by
  rw [box_response_step]
  congr 1
  funext v
  rw [show v.val = 0 by omega]
  rfl

theorem one_round (f : ℕ → Line → EReal) (p : SupportPolicy (E := Line))
    (hf : f 0 = constantCosts 0) :
    boxPath low high 0 (boxResponse low high 0 f p) 1 =
      boxPath low high 0 (boxResponse low high 0 constantCosts p) 1 := by
  apply box_policy_prefix
  intro j hj
  have : j = 0 := by omega
  exact this.symm ▸ hf

end Tests.OnlineBoxResponseCanary

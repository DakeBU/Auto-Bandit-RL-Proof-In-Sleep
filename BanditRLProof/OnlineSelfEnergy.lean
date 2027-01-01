import BanditRLProof.OnlineSelfFloor

/-!
Francesco Orabona, arXiv 1912.13213v10, Definition 4.26 and Remark 4.27, pp. 16–17, 41 and 43–45.
Use the Euclidean dual identity to read the general condition as a squared norm bound. When costs and s are nonnegative this controls every played gradient by the current cost.
-/

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
noncomputable section
namespace BanditRL.OnlineSmallLoss

theorem self_euclidean {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → EReal) (V : Set E) (s : ℝ) :
    SelfBoundedOn (fun z => ‖z‖) f V s ↔
      SourceProper f ∧ (∃ b : ℝ, ∀ y, (b : EReal) ≤ f y) ∧
      (∀ x ∈ V, (SourceSubdifferential f x).Nonempty) ∧
      ∀ x ∈ V, ∀ g ∈ SourceSubdifferential f x,
        ‖g‖ ^ 2 ≤ 2 * s * ((f x).toReal - (⨅ y, f y).toReal) := by
  have he : normLaw (fun x : E => ‖x‖) :=
    ⟨norm_nonneg, fun _ => norm_eq_zero, fun r z => norm_smul r z, norm_add_le⟩
  simp only [SelfBoundedOn, he, true_and, euclidean_dual]

theorem self_energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → EReal) (V : Set E) (s : ℝ) (hf : SelfBoundedOn (fun z => ‖z‖) f V s)
    (hs : 0 ≤ s) (hn : ∀ y, 0 ≤ f y) (x : E) (hx : x ∈ V)
    (g : E) (hg : g ∈ SourceSubdifferential f x) :
    ‖g‖ ^ 2 ≤ 2 * s * (f x).toReal := by
  have h := self_lower (fun z => ‖z‖) f V s hf hs 0
    (fun y => by simpa using hn y) x hx g hg
  simpa only [euclidean_dual,sub_zero] using h

end BanditRL.OnlineSmallLoss

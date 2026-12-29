import BanditRLProof.RL.BoundedResiduals

open MeasureTheory BanditRLProof.StageControl
open BanditRLProof.RL.BellmanRank

namespace Tests.BoundedResidualsCanary

theorem unit_cap {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : Model S A) (q : ℕ → S × A → ℝ) (ρ : ℕ → S → A)
    (hc : consistent 1 q ρ) (hb : ∀ x, |q 0 x| ≤ 1) (x : S × A) (y : S) :
    |BanditRLProof.RL.BellmanRank.residual M 1 0 q x y| ≤ 3 := by
  have hh : ∀ i < 1, ∀ x, |q i x| ≤ 1 := by simpa using hb
  convert (loss_integrable M 1 0 Nat.one_pos q ρ 1 hc hh).1 x y using 1
  norm_num

theorem at_terminal {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    {H : ℕ} {q : ℕ → S × A → ℝ} {ρ : ℕ → S → A}
    (hc : consistent H q ρ) (hb : ∀ i < H, ∀ x, |q i x| ≤ 0) (s : S) :
    predicted H q H s = 0 :=
  abs_nonpos_iff.mp (prediction_size hc hb le_rfl H s)

end Tests.BoundedResidualsCanary

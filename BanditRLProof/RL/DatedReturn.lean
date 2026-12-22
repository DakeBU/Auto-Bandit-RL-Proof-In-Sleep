import BanditRLProof.RL.StageSuffix

/-!
Agarwal et al., June 27, 2026. Lemma 8.16, p. 105. Relate the existing history-aware
evaluator to chronological policy return at any fixed starting date.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- Value of a deterministic dated policy started with an empty history. -/
def returnAt {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (H : ℕ) (π : ℕ → S → A) (hp : ∀ i, Measurable (π i))
    (h : ℕ) : S → ℝ :=
  runV (reverseData M H) (dated H π hp) (H-h) (fun _ => Sum.inl ())

theorem dated_step {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (H : ℕ) (π : ℕ → S → A) (hp : ∀ i, Measurable (π i))
    (h : ℕ) (hh : h < H) (p : Past S A) (s : S) :
    runV (reverseData M H) (dated H π hp) (H-h) p s =
    M.r h (s,π h s) +
      ∫ y, runV (reverseData M H) (dated H π hp) (H-(h+1)) (push p (s,π h s)) y
        ∂M.P h (s,π h s) := by
  rw [dated_value M H π hp h hh p s,show H-h = H-(h+1)+1 by omega,runQ_step]
  simp only [reverseData,show H-1-(H-(h+1)) = h by omega]

theorem dated_return :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (H : ℕ) (π : ℕ → S → A) (hp : ∀ i, Measurable (π i)),
    (∀ h ≤ H, ∀ p, runV (reverseData M H) (dated H π hp) (H-h) p =
      returnAt M H π hp h) ∧
    (∀ s, returnAt M H π hp H s = 0) ∧
    ∀ h < H, ∀ s, returnAt M H π hp h s =
      M.r h (s,π h s) + ∫ y, returnAt M H π hp (h+1) y ∂M.P h (s,π h s) := by
  intro S A _ _ M H π hp
  have he (h : ℕ) (hh : h ≤ H) (p : Past S A) :
      runV (reverseData M H) (dated H π hp) (H-h) p = returnAt M H π hp h := by
    induction hh using Nat.decreasingInduction generalizing p with
    | self => funext s; simp [returnAt,runV,runQ]
    | of_succ i hi ih =>
      funext s
      unfold returnAt
      rw [dated_step M H π hp i hi,dated_step M H π hp i hi]
      simp only [ih]
  refine ⟨he,fun s => by simp [returnAt,runV,runQ],?_⟩
  intro h hh s
  exact (dated_step M H π hp h hh (fun _ => Sum.inl ()) s).trans
    (by rw [he (h+1) hh (push _ _)])

end BanditRLProof.RL.BellmanRank

import BanditRLProof.RL.AverageResidual

/-!
Agarwal et al., June 27, 2026. Chapter 8, p. 97. Exact scores have zero mean residual at
every pair. Both columns of average errors therefore vanish.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem exact_value_integrable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] (M : Model S A) {H : ℕ} (hH : 0 < H)
    {q : ℕ → S × A → ℝ} {ρ : ℕ → S → A}
    (hc : consistent H q ρ) (he : realizes M H q)
    (h : ℕ) (hh : h ≤ H) (ν : Measure S) [IsProbabilityMeasure ν] :
    Integrable (predicted H q h) ν := by
  obtain ⟨hp,ho⟩ := realized_greedy M H hH q ρ hc he
  let p : Past S A := fun _ => Sum.inl ()
  rw [hp h hh,← show runV (reverseData M H) (dated H ρ hc.1) (H-h) p =
    envelope (atStage M H h) from funext fun s => ((ho h hh p).2 s).2]
  exact runV_int _ _ _ _ _

theorem realized_errors :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : Model S A) (μ : Measure S) (H h : ℕ), h < H →
    ∀ (π ρ : ℕ → S → A) (q : ℕ → S × A → ℝ),
    consistent H q ρ → realizes M H q →
    (∀ x, Integrable (residual M H h q x) (M.P h x) ∧ stepMean M H h q x = 0) ∧
    vError M μ H h π ρ q = 0 ∧ qError M μ H h π q = 0 := by
  intro S A _ _ _ M μ H h hh π ρ q hc he
  have hH := Nat.zero_lt_of_lt hh
  have hx (x : S × A) :
      Integrable (residual M H h q x) (M.P h x) ∧ stepMean M H h q x = 0 := by
    have hi := exact_value_integrable M hH hc he (h+1) hh (M.P h x)
    have ha := integrable_const (μ := M.P h x) (q h x - M.r h x)
    refine ⟨ha.sub hi,?_⟩
    simp only [stepMean,residual]
    rw [integral_sub ha hi,integral_const,probReal_univ,one_smul,
      (realized_greedy M H hH q ρ hc he).1 (h+1) hh,he h hh,
      (switch_seed M H).2.1 h hh x,add_sub_cancel_left,sub_self]
  refine ⟨hx,?_⟩
  have hz : stepMean M H h q = fun _ => 0 := funext fun x => (hx x).2
  simp [vError,qError,hz]

end BanditRLProof.RL.BellmanRank

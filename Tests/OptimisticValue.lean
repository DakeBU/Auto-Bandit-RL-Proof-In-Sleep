import BanditRLProof.RL.OptimisticValue

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory
open BanditRLProof.RL.BellmanRank

namespace Tests.OptimisticValueCanary

theorem both_modes (M : Model Unit Unit) (q : Unit → ℕ → Unit × Unit → ℝ)
    (hc : consistent 1 (q ()) (fun _ _ => ())) (hz : realizes M 1 (q ())) (b : Bool) :
    modeError b M () 1 q (fun _ _ _ => ()) 0 () () = 0 :=
  mode_zero b M () (q := q) (π := fun _ _ _ => ()) (z := ()) hc hz 0 Nat.one_pos ()

theorem singleton_optimum (M : Model Unit Unit) (q : Unit → ℕ → Unit × Unit → ℝ)
    (hc : consistent 1 (q ()) (fun _ _ => ())) (hz : realizes M 1 (q ())) (b : Bool) :
    envelope (atStage M 1 0) () ≤ predicted 1 (q ()) 0 () := by
  let π := fun (_ : Unit) (_ : ℕ) (_ : Unit) => ()
  let f := fun (_ : ℕ) => ()
  let e := fun (_ _ : ℕ) (_ : Unit) => (0:ℝ)
  have ha : accurate 1 1 0 e (modeError b M () 1 q π) f := by
    intro t _ h hh g
    cases g
    rw [mode_zero b M () (q := q) (π := π) (z := ()) hc hz h hh (f t)]
    simp [e]
  obtain ⟨hs,ho⟩ := optimistic_value b M () 1 1 0 q π f e ()
    Nat.one_pos (fun _ => hc) hz ha
  exact ho (fun t ht => ⟨hs t ht.le,fun j _ => by cases j;exact le_rfl⟩) 0 Nat.one_pos

end Tests.OptimisticValueCanary

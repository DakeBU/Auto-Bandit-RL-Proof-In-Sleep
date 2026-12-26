import BanditRLProof.RL.FiniteDraws

open MeasureTheory
open BanditRLProof.RL.BellmanRank

namespace Tests.FiniteDrawsCanary

theorem switch_mean (f : ℝ → Bool)
    (hf : ∀ b, MeasurableSet {x | f x = b}) :
    Measurable (fun x => if f x then (2:ℝ) else -1) :=
  measurable_by_fibers f hf (fun b => if b then 2 else -1)

theorem countably_many (a : ℕ → ℝ) :
    Measurable (fun i => a (i:ℕ)) :=
  measurable_by_fibers id (fun i => measurableSet_singleton i) a

end Tests.FiniteDrawsCanary

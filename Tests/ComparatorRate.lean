import BanditRLProof.RL.ComparatorRate

open BanditRLProof.RL.LinUCB
open BanditRLProof.RL.BellmanRank

namespace Tests.ComparatorRateCanary

theorem exact_family :
    let T := rankRounds 1 1 1 1 1
    let E := fun (_ : ℕ) (_ _ : Unit) => (0:ℝ)
    let f := fun (_ : ℕ) => ()
    ∃ t < T, diagonalSum 1 E (f t) + 2 ≤ 9 * Real.sqrt (rankLog 1 1 1 1 1) := by
  intro T E f
  let e := fun (_ _ : ℕ) (_ : Unit) => (0:ℝ)
  have hf : ∀ h < 1, ∃ X W : Unit → EuclideanSpace ℝ (Fin 1), factors (E h) X W 1 1 := by
    intro h _
    exact ⟨0,0,by simp [E,factors]⟩
  obtain ⟨t,ht,_,hs⟩ := comparator_rate 1 1 1 1 1 e E f Nat.one_pos Nat.one_pos le_rfl
    le_rfl zero_lt_one hf (by intro i _ h _ g; norm_num [E,e])
    (by intro i _ h _; simp [e])
  exact ⟨t,ht,by simpa using hs⟩

theorem one_choice (e : ℕ → ℕ → Unit → ℝ) (E : ℕ → Unit → Unit → ℝ)
    (hf : ∃ X W : Unit → EuclideanSpace ℝ (Fin 1), factors (E 0) X W 1 1)
    (ha : accurate 1 (rankRounds 1 1 1 1 1) 1 e E (fun _ => ()))
    (hs : ∀ t < rankRounds 1 1 1 1 1,
      () ∈ survivors 1 (Real.sqrt (rankRounds 1 1 1 1 1) * 1) e t) :
    |E 0 () ()| ≤ 7 * Real.sqrt (rankLog 1 1 1 1 1) := by
  obtain ⟨_,_,hb,_⟩ := comparator_rate 1 1 1 1 1 e E (fun _ => ())
    Nat.one_pos Nat.one_pos le_rfl le_rfl zero_lt_one
    (by intro h hh; rwa [Nat.lt_one_iff.mp hh]) ha hs
  simpa [diagonalSum] using hb

end Tests.ComparatorRateCanary

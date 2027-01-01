import BanditRLProof.RL.AdjustedTree
/-!
Agarwal et al., June 27, 2026, Appendix B, pp. 202–206, Steps 2–4. Adaptive counts and final transition signals.
For the adjusted means give a deterministic comparison along a fixed query list.
-/

open Finset
noncomputable section
namespace BanditRLProof.LinearTree

/-- Repeat the initial action if the successor is terminal and otherwise try the alternative. -/
def retry {A : Type*} (a b : A) (y : Option (List A)) : A :=
  match y with
  | none => a
  | some _ => b

/-- Count the choices of the hidden action across two root queries. -/
def hits {A : Type*} [DecidableEq A] (a b k : A) : ℕ :=
  (if a = k then 1 else 0) +
    if retry a b (treeNext k (some []) a) = k then 1 else 0

/-- The current action and, strictly below the cutoff, the actions in the supplied history. -/
def exposed {A : Type*} [DecidableEq A] (m : ℕ) (s : Option (List A)) (a : A) : Finset A :=
  insert a (if (s.getD []).length + 1 < m then (s.getD []).toFinset else ∅)

theorem hits_eq {A : Type*} [DecidableEq A] (a b k : A) (hab : a ≠ b) :
    hits a b k = (if a = k then 2 else 0) + (if b = k then 1 else 0) := by
  by_cases h : a = k
  · subst k
    simp [hits,treeNext,retry,Ne.symm hab]
  · simp [hits,treeNext,retry,h]

theorem excess_count :
  ∀ {A : Type*} [DecidableEq A] [Fintype A] (a b : A), a ≠ b →
    (∑ k : A, hits a b k) = 3 ∧
    (2:ℝ) / Fintype.card A < (∑ k : A, (hits a b k : ℝ)) / Fintype.card A ∧
    (Finset.univ.filter (fun k => hits a b k ≠ 0)).card = 2 := by
  intro A _ _ a b hab
  have hn : (∑ k : A, hits a b k) = 3 := by
    simp [hits_eq a b _ hab, sum_add_distrib]
  refine ⟨hn,?_,?_⟩
  · haveI : Nonempty A := ⟨a⟩
    have he : (∑ k : A, (hits a b k : ℝ)) = 3 := by exact_mod_cast hn
    rw [he]
    exact div_lt_div_of_pos_right (by norm_num) (by positivity)
  · have he : (univ.filter (fun k => hits a b k ≠ 0)) = {a,b} := by
      ext k
      by_cases ha : a = k
      · subst k
        simp [hits_eq a b _ hab]
      by_cases hb : b = k
      · subst k
        simp [hits_eq a b _ hab,hab]
      simp [hits_eq a b _ hab,ha,hb,Ne.symm ha,Ne.symm hb]
    rw [he]
    simp [hab]

theorem last_signal :
  ∀ {A : Type*} [DecidableEq A] (a b : A), a ≠ b →
    listed 1 (some [b]) ∧ ∀ k, (treeNext k (some [b]) a = none ↔ k = a) := by
  intro A _ a b hab
  refine ⟨by simp [listed],?_⟩
  intro k
  by_cases h : a = k
  · simp [treeNext,h]
  · simp [treeNext,h,hab,Ne.symm h]

theorem exposed_size {A : Type*} [DecidableEq A] {m : ℕ} (hm : 0 < m)
    (s : Option (List A)) (a : A) : (exposed m s a).card ≤ m := by
  unfold exposed
  split
  next h =>
    exact (card_insert_le _ _).trans (le_trans (Nat.add_le_add_right
      (List.toFinset_card_le (s.getD [])) 1) h.le)
  · simpa using hm

theorem outside_exposed :
  ∀ {A : Type*} [DecidableEq A] [Finite A] {d : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ),
    separated ρ v → ∀ (H h m : ℕ) (s : Option (List A)) (a : A),
      0 < m → m ≤ H → h < H → listed h s →
      (exposed m s a).card ≤ m ∧
      ∀ k, k ∉ exposed m s a →
        treeNext k s a = referenceNext s a ∧
        |adjustedMean ρ v k H h s a - referenceMean ρ H h s a| ≤ 3/2 * (1/2:ℝ)^m := by
  intro A _ _ d ρ v hv H h m s a hm hmH hh hs
  refine ⟨exposed_size hm s a,?_⟩
  intro k hk
  have ha : a ≠ k := by
    rintro rfl
    exact hk (mem_insert_self _ _)
  refine ⟨(reference_gap ρ v hv H h k s a hh hs ha).1,
    depth_bound ρ v hv H h m k s a hmH hh hs ha ?_⟩
  intro ht hmem
  apply hk
  cases s with
  | none => simp at hmem
  | some l =>
    have he : l.length = h := hs.1
    simp [exposed,he,ht,show k ∈ l from hmem]

theorem transcript_cover :
  ∀ {A : Type*} [DecidableEq A] (m : ℕ) (xs : List (Option (List A) × A)),
    0 < m →
    (xs.toFinset.biUnion (fun z => exposed m z.1 z.2)).card ≤ xs.length * m := by
  intro A _ m xs hm
  calc
    _ ≤ ∑ z ∈ xs.toFinset, (exposed m z.1 z.2).card := card_biUnion_le
    _ ≤ ∑ _z ∈ xs.toFinset, m := sum_le_sum fun z _ => exposed_size hm z.1 z.2
    _ = xs.toFinset.card * m := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (List.toFinset_card_le xs)

end BanditRLProof.LinearTree

import BanditRLProof.RL.ProductSelection

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 75, 77.
Show that visits use distinct entries of the finite table.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

def rowAddress {S A H K : ℕ} (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (k : Fin K) (h : Fin H) :
    Fin H × (Fin S × Fin A) × Fin K :=
  let p := (x k.val h.val,a k.val h.val)
  (h,p,⟨stageVisits x a h.val k.val p,lt_of_le_of_lt (stage_visits_le x a h.val k.val p) k.isLt⟩)

theorem later_visit_strict {S A : ℕ} (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (h j k : ℕ) (hj : j < k) :
    stageVisits x a h j (x j h,a j h) < stageVisits x a h k (x j h,a j h) := by
  let f := fun i => (x i h,a i h)
  have hm := pullCount_mono f (f j) (s:=j+1) (t:=k) hj
  rw [pullCount_succ,if_pos rfl] at hm
  exact hm

theorem address_agrees {S A H K : ℕ} (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A)
    (y : ℕ → ℕ → Fin S) (b : ℕ → ℕ → Fin A) (k : Fin K) (h : Fin H)
    (hs : ∀ j ≤ k.val, (x j h.val,a j h.val) = (y j h.val,b j h.val)) :
    rowAddress x a k h = rowAddress y b k h := by
  have hpair := hs k.val le_rfl
  have he : ∀ p, stageVisits x a h.val k.val p = stageVisits y b h.val k.val p := by
    intro p
    exact pullCount_eq_of_forall_lt (fun i => (x i h.val,a i h.val))
      (fun i => (y i h.val,b i h.val)) p k.val fun j hj => hs j hj.le
  refine Prod.ext rfl (Prod.ext hpair (Fin.ext ?_))
  change stageVisits x a h.val k.val (x k.val h.val,a k.val h.val) =
    stageVisits y b h.val k.val (y k.val h.val,b k.val h.val)
  rw [he,hpair]

theorem address_injective {S A H K : ℕ} (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) :
    Function.Injective (fun t : Fin K × Fin H => rowAddress x a t.1 t.2) := by
  have neq (j k : Fin K) (h : Fin H) (hj : j.val < k.val)
      (he : rowAddress x a j h = rowAddress x a k h) : False := by
    have hp : (x j.val h.val,a j.val h.val) = (x k.val h.val,a k.val h.val) :=
      congrArg (fun r => r.2.1) he
    have hn : stageVisits x a h.val j.val (x j.val h.val,a j.val h.val) =
        stageVisits x a h.val k.val (x k.val h.val,a k.val h.val) :=
      congrArg (fun r => r.2.2.val) he
    rw [← hp] at hn
    exact (later_visit_strict x a h.val j.val k.val hj).ne hn
  rintro ⟨j,h⟩ ⟨k,l⟩ he
  change rowAddress x a j h = rowAddress x a k l at he
  have hdate : h = l := congrArg Prod.fst he
  subst l
  rcases lt_trichotomy j.val k.val with lt|eq|gt
  · exact False.elim (neq j k h lt he)
  · rw [Fin.ext eq]
  · exact False.elim (neq k j h gt he.symm)

end BanditRLProof.RL.TabularExploration

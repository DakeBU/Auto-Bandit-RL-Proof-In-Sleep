import BanditRLProof.RL.VisitAddress

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 75, 77.
Verify that changing the entry about to be read preserves all earlier observations and the present decision.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

def pastAgrees {S A : ℕ} (H k : ℕ) (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A)
    (y : ℕ → ℕ → Fin S) (b : ℕ → ℕ → Fin A) : Prop :=
  ∀ j < k, ∀ l < H, x j l = y j l ∧ a j l = b j l ∧ x j (l+1) = y j (l+1)

def tableExecution {S A H K : ℕ} (s₀ : Fin S)
    (x : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin S)
    (a : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin A)
    (π : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin S → Fin A) : Prop :=
  ∀ k : Fin K, (∀ ω, x ω k.val 0 = s₀) ∧
    (∀ ω v, pastAgrees H k.val (x ω) (a ω) (x v) (a v) → ∀ l < H, π ω k.val l = π v k.val l) ∧
    ∀ ω (h : Fin H), a ω k.val h.val = π ω k.val h.val (x ω k.val h.val) ∧
      x ω k.val (h.val+1) = ω (rowAddress (x ω) (a ω) k h)

theorem prefix_agrees {S A H K : ℕ} (s₀ : Fin S)
    (x : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin S)
    (a : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin A)
    (π : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin S → Fin A)
    (hr : tableExecution s₀ x a π) (k : Fin K) (ω : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S)) (v : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S))
    (hp : pastAgrees H k.val (x ω) (a ω) (x v) (a v)) (t : ℕ) (ht : t ≤ H)
    (hs : ∀ l : Fin H, l.val < t →
      ω (rowAddress (x ω) (a ω) k l) = v (rowAddress (x ω) (a ω) k l)) :
    (∀ j ≤ t, x ω k.val j = x v k.val j) ∧ (∀ j < t, a ω k.val j = a v k.val j) := by
  have actions (j : ℕ) (hj : j < H) (he : x ω k.val j = x v k.val j) :
      a ω k.val j = a v k.val j := by
    have left := ((hr k).2.2 ω ⟨j,hj⟩).1
    have right := ((hr k).2.2 v ⟨j,hj⟩).1
    exact left.trans ((congr ((hr k).2.1 ω v hp j hj) he).trans right.symm)
  have states : ∀ j ≤ t, x ω k.val j = x v k.val j := by
    intro j hj
    induction j with
    | zero => exact ((hr k).1 ω).trans ((hr k).1 v).symm
    | succ j ih =>
      let l : Fin H := ⟨j,lt_of_lt_of_le hj ht⟩
      have same : rowAddress (x ω) (a ω) k l = rowAddress (x v) (a v) k l := by
        apply address_agrees
        intro i hi
        rcases hi.eq_or_lt with rfl|hlt
        · have he := ih (by omega)
          exact Prod.ext he (actions j l.isLt he)
        · obtain ⟨hx,ha,_⟩ := hp i hlt j l.isLt
          exact Prod.ext hx ha
      exact ((hr k).2.2 ω l).2.trans ((hs l hj).trans
        ((congrArg v same).trans ((hr k).2.2 v l).2.symm))
  exact ⟨states,fun j hj => actions j (lt_of_lt_of_le hj ht) (states j hj.le)⟩

theorem past_preserved {S A H K : ℕ} (s₀ : Fin S)
    (x : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin S)
    (a : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin A)
    (π : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin S → Fin A)
    (hr : tableExecution s₀ x a π) (k : Fin K) (h : Fin H)
    (ω : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S)) (z : Fin S) :
    let v := Function.update ω (rowAddress (x ω) (a ω) k h) z
    pastAgrees H k.val (x ω) (a ω) (x v) (a v) := by
  let v := Function.update ω (rowAddress (x ω) (a ω) k h) z
  have past : ∀ j ≤ k.val, pastAgrees H j (x ω) (a ω) (x v) (a v) := by
    intro j hj
    induction j with
    | zero => exact fun _ hi => False.elim (Nat.not_lt_zero _ hi)
    | succ j ih =>
      have prev := ih (by omega)
      let i : Fin K := ⟨j,lt_trans hj k.isLt⟩
      have same (l : Fin H) (_ : l.val < H) :
          ω (rowAddress (x ω) (a ω) i l) = v (rowAddress (x ω) (a ω) i l) := by
        refine (Function.update_of_ne (α := Fin H × (Fin S × Fin A) × Fin K) (β := fun _ => Fin S) ?_ z ω).symm
        intro he
        have e : (i,l) = (k,h) := address_injective (x ω) (a ω) he
        exact (show j < k.val from hj).ne (congrArg (fun t => t.1.val) e)
      obtain ⟨xs,as⟩ := prefix_agrees s₀ x a π hr i ω v prev H le_rfl same
      intro m hm l hl
      rcases (Nat.le_of_lt_succ hm).eq_or_lt with rfl|hlt
      · exact ⟨xs l hl.le,as l hl,xs (l+1) hl⟩
      · exact prev m hlt l hl
  exact past k.val le_rfl

theorem decision_preserved {S A H K : ℕ} (s₀ : Fin S)
    (x : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin S)
    (a : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin A)
    (π : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin S → Fin A)
    (hr : tableExecution s₀ x a π) (k : Fin K) (h : Fin H)
    (ω : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S)) (z : Fin S) :
    let v := Function.update ω (rowAddress (x ω) (a ω) k h) z
    pastAgrees H k.val (x ω) (a ω) (x v) (a v) ∧
    (∀ l < H, π ω k.val l = π v k.val l) ∧
    (∀ j < h.val, x ω k.val j = x v k.val j ∧ a ω k.val j = a v k.val j ∧
      x ω k.val (j+1) = x v k.val (j+1)) ∧
    x ω k.val h.val = x v k.val h.val ∧ a ω k.val h.val = a v k.val h.val := by
  let v := Function.update ω (rowAddress (x ω) (a ω) k h) z
  have hp : pastAgrees H k.val (x ω) (a ω) (x v) (a v) := past_preserved s₀ x a π hr k h ω z
  have same (l : Fin H) (hl : l.val < h.val) :
      ω (rowAddress (x ω) (a ω) k l) = v (rowAddress (x ω) (a ω) k l) := by
    refine (Function.update_of_ne (α := Fin H × (Fin S × Fin A) × Fin K) (β := fun _ => Fin S) ?_ z ω).symm
    intro he
    exact hl.ne (congrArg (fun p => p.1.val) he)
  obtain ⟨xs,as⟩ := prefix_agrees s₀ x a π hr k ω v hp h.val h.isLt.le same
  have pol := (hr k).2.1 ω v hp
  have eq := xs h.val le_rfl
  refine ⟨hp,pol,fun j hj => ⟨xs j hj.le,as j hj,xs (j+1) hj⟩,eq,?_⟩
  exact ((hr k).2.2 ω h).1.trans
    ((congr (pol h.val h.isLt) eq).trans ((hr k).2.2 v h).1.symm)

theorem address_preserved {S A H K : ℕ} (s₀ : Fin S)
    (x : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin S)
    (a : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin A)
    (π : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin S → Fin A)
    (hr : tableExecution s₀ x a π) (k : Fin K) (h : Fin H)
    (ω : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S)) (z : Fin S) :
    let v := Function.update ω (rowAddress (x ω) (a ω) k h) z
    rowAddress (x v) (a v) k h = rowAddress (x ω) (a ω) k h := by
  obtain ⟨hp,_,_,hx,ha⟩ := decision_preserved s₀ x a π hr k h ω z
  apply address_agrees
  intro j hj
  rcases hj.eq_or_lt with rfl|hlt
  · exact Prod.ext hx.symm ha.symm
  · obtain ⟨he,hf,_⟩ := hp j hlt h.val h.isLt
    exact Prod.ext he.symm hf.symm

end BanditRLProof.RL.TabularExploration

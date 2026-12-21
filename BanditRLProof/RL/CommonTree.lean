import BanditRLProof.RL.TreeBackup
/-!
Agarwal et al., June 27, 2026, Appendix B, pp. 202–205. Alternative repair of the all-state Bellman equation.
Early stopping preserves the live trajectory but exposes a membership query.
-/

open Matrix BanditRLProof.FixedRegression BanditRLProof.StageControl
noncomputable section
namespace BanditRLProof.LinearTree

/-- A terminal state or a repetition-free history at the queried depth. -/
def listed {A : Type*} (h : ℕ) (s : Option (List A)) : Prop :=
  match s with
  | none => True
  | some l => l.length = h ∧ l.Nodup

/-- First repair. Stop also when the hidden action has appeared in the history. -/
def completeNext {A : Type*} [DecidableEq A] (k : A) (s : Option (List A)) (a : A) :=
  if k ∈ s.getD [] then none else treeNext k s a

/-- Score on the newly stopped histories and the original mean elsewhere. -/
def completeMean {A : Type*} [DecidableEq A] {d : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ)
    (k : A) (H h : ℕ) (s : Option (List A)) (a : A) : ℝ :=
  if k ∈ s.getD [] then treeScore ρ v k (s,a) else treeMean ρ v k H h s a

/-- Successor independent of the hidden action, stopping only on repeats or terminal input. -/
def referenceNext {A : Type*} [DecidableEq A] (s : Option (List A)) (a : A) : Option (List A) :=
  match s with
  | none => none
  | some l => if a ∈ l then none else some (a::l)

/-- Reference mean with zero final response and zero reward on stopping. -/
def referenceMean {A : Type*} [DecidableEq A] (ρ : ℝ) (H h : ℕ)
    (s : Option (List A)) (a : A) : ℝ :=
  if h+1 = H ∨ referenceNext s a = none then 0 else -decay ρ (h+1)

theorem live_iff {A : Type*} (k : A) (h : ℕ) (s : Option (List A)) :
    live k h s ↔ listed h s ∧ k ∉ s.getD [] := by
  cases s <;> simp [live,listed,and_assoc]

theorem preserved_path :
  ∀ {A : Type*} [DecidableEq A] {d : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ)
    (H h : ℕ) (k : A) (s : Option (List A)) (a : A), live k h s →
    completeNext k s a = treeNext k s a ∧
    completeMean ρ v k H h s a = treeMean ρ v k H h s a ∧
    live k (h+1) (completeNext k s a) := by
  intro A _ d ρ v H h k s a hs
  have hn := ((live_iff k h s).mp hs).2
  rw [completeNext,completeMean,if_neg hn,if_neg hn]
  exact ⟨rfl,rfl,live_next h k a s hs⟩

theorem terminal_max {A : Type*} [DecidableEq A] [Nonempty A] {d : ℕ}
    (ρ : ℝ) (v : A → Fin d → ℝ) (k : A) :
    envelope (treeScore ρ v k) none = 0 := by
  simp [envelope,treeScore,table,treeFeature]

theorem complete_equation :
  ∀ {A : Type*} [DecidableEq A] [Finite A] {d : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ),
    separated ρ v → ∀ (H h : ℕ) (k : A) (s : Option (List A)) (a : A),
      h < H → listed h s →
      listed (h+1) (completeNext k s a) ∧
        treeScore ρ v k (s,a) = completeMean ρ v k H h s a +
          if h+1 = H then 0 else envelope (treeScore ρ v k) (completeNext k s a) := by
  intro A _ _ d ρ v hv H h k s a hh hs
  letI : Nonempty A := ⟨k⟩
  by_cases hk : k ∈ s.getD []
  · simp [completeNext,completeMean,hk,listed,terminal_max]
  have hl := (live_iff k h s).mpr ⟨hs,hk⟩
  obtain ⟨he,hr,ht⟩ := preserved_path ρ v H h k s a hl
  refine ⟨((live_iff _ _ _).mp ht).1, ?_⟩
  rw [he,hr]
  exact (live_backup ρ v hv H h k s a hh hl).2.1

theorem stopping_test {A : Type*} [DecidableEq A] (k a : A)
    (s : List A) (ha : a ∉ s) :
    completeNext k (some s) a = none ↔ k ∈ a :: s := by
  by_cases hk : k ∈ s
  · simp [completeNext,hk]
  · by_cases e : a = k
    · simp [completeNext,treeNext,e]
    · simp [completeNext,treeNext,e,hk,ha,Ne.symm e]

theorem quiet_query :
  ∀ {A : Type*} [DecidableEq A] {d : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ),
    separated ρ v → ∀ (H h : ℕ) (k : A) (s : Option (List A)) (a : A),
      h < H → listed h s → k ∉ a :: s.getD [] →
      completeNext k s a = referenceNext s a ∧
        |completeMean ρ v k H h s a - referenceMean ρ H h s a| ≤
          if h+1 = H then decay ρ H / 2 else 0 := by
  intro A _ d ρ v hv H h k s a _ hs hk
  have ha : a ≠ k := fun e => hk (by simp [e])
  have hn : k ∉ s.getD [] := fun he => hk (List.mem_cons_of_mem _ he)
  have he : treeNext k s a = referenceNext s a := by
    cases s <;> simp [treeNext,referenceNext,ha]
  rw [completeNext,if_neg hn,he,completeMean,if_neg hn,treeMean,he,referenceMean]
  refine ⟨rfl,?_⟩
  by_cases ht : h+1 = H
  · simp only [ht,true_or,if_true,sub_zero]
    cases s with
    | none =>
      simp only [treeScore,table,treeFeature,dotProduct_zero,abs_zero]
      exact (half_pos (decay_pos hv.1 _)).le
    | some l =>
      obtain ⟨hl,_⟩ := hs
      simpa only [hl,ht] using competitor_abs hv l k a ha
  · have hr : referenceNext s a = none → treeScore ρ v k (s,a) = 0 := by
      intro hr
      cases s with
      | none => simp [treeScore,table,treeFeature]
      | some l =>
        apply repeated_score
        by_contra he'
        simp [referenceNext,he'] at hr
    by_cases h0 : referenceNext s a = none
    · simp [h0,hr h0,ht]
    · simp [h0,ht]

theorem probe_means :
  let v := testPair
  let s := some ([0] : List (Fin 2))
  listed 1 s ∧
    completeNext 0 s 1 = none ∧ completeNext 1 s 1 = none ∧
    completeMean (1/6) v 0 3 1 s 1 = 1/9 ∧
    completeMean (1/6) v 1 3 1 s 1 = 2/3 := by
  intro v s
  refine ⟨by simp [listed,s],?_,?_,?_,?_⟩
  · norm_num [completeNext,s]
  · norm_num [completeNext,s,treeNext]
  · norm_num [completeMean,s]
    have ht := score_failure
    exact ht.2.2.2.2.2.1
  · norm_num [completeMean,s,treeMean,treeNext,v,testPair,treeScore,table,treeFeature,carryVec,
      decay,dotProduct,Fin.sum_univ_two]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 35 by norm_num)]

end BanditRLProof.LinearTree

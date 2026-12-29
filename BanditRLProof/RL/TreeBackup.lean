import BanditRLProof.RL.LinearTree
/-!
Agarwal et al., June 27, 2026, Appendix B, pp. 202–204. Check the stated all-state equation and the restriction to live states.
The mean reward can be negative. No conclusion about the query lower bound follows here.
-/

open Matrix BanditRLProof.FixedRegression BanditRLProof.StageControl
noncomputable section
namespace BanditRLProof.LinearTree

/-- Deterministic transition, terminating after a repeated or distinguished action. -/
def treeNext {A : Type*} [DecidableEq A] (k : A)
    (s : Option (List A)) (a : A) : Option (List A) :=
  match s with
  | none => none
  | some l => if a ∈ l ∨ a = k then none else some (a :: l)

/-- Mean reward for the deterministic successor, including the final date. -/
def treeMean {A : Type*} [DecidableEq A] {d : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ)
    (k : A) (H h : ℕ) (s : Option (List A)) (a : A) : ℝ :=
  if h+1 = H ∨ treeNext k s a = none then treeScore ρ v k (s,a) else -decay ρ (h+1)

/-- One Bellman backup of the linear candidate using the shared action envelope. -/
def treeBackup {A : Type*} [DecidableEq A] {d : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ)
    (k : A) (H h : ℕ) (s : Option (List A)) (a : A) : ℝ :=
  treeMean ρ v k H h s a +
    if h+1 = H then 0 else envelope (treeScore ρ v k) (treeNext k s a)

/-- Terminal state or a legal history at depth h without the distinguished action. -/
def live {A : Type*} (k : A) (h : ℕ) (s : Option (List A)) : Prop :=
  match s with
  | none => True
  | some l => l.length = h ∧ l.Nodup ∧ k ∉ l

theorem repeated_score {A : Type*} [DecidableEq A] {d : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ)
    (s : List A) (k a : A) (ha : a ∈ s) :
    treeScore ρ v k (some s,a) = 0 := by
  change v k ⬝ᵥ carryVec ρ v (a::s) = 0
  rw [carryVec,if_pos ha,dotProduct_zero]

theorem repeat_failure :
  ∀ {A : Type*} [DecidableEq A] {d : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ),
    separated ρ v → ∀ (H : ℕ) (s : List A) (k : A),
      s.length < H → s.Nodup → k ∈ s →
      treeScore ρ v k (some s,k) = 0 ∧ treeScore ρ v k (some s,k) < decay ρ s.length / 2 := by
  intro A _ d ρ v hv H s k _ _ hk
  rw [repeated_score ρ v s k k hk]
  exact ⟨rfl,half_pos (decay_pos hv.1 _)⟩

theorem off_path_upper {A : Type*} [DecidableEq A] {d : ℕ} {ρ : ℝ} {v : A → Fin d → ℝ}
    (hv : separated ρ v) (s : List A) (k : A) (hk : k ∈ s) :
    envelope (treeScore ρ v k) (some s) ≤ decay ρ s.length / 4 := by
  letI : Nonempty A := ⟨k⟩
  apply ciSup_le
  intro a
  by_cases h : a = k
  · subst a
    rw [repeated_score ρ v s k k hk]
    exact div_nonneg (decay_pos hv.1 _).le (by norm_num)
  exact competitor_upper hv s k a h

theorem off_gap :
  ∀ {A : Type*} [DecidableEq A] [Finite A] {d : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ),
    separated ρ v → ∀ (H : ℕ) (s : List A) (k a : A),
      s.length+1 < H → s.Nodup → k ∈ s → a ∉ s →
      treeBackup ρ v k H s.length (some s) a ≤ -(3/4) * decay ρ (s.length+1) ∧
        -(decay ρ (s.length+1))/2 ≤ treeScore ρ v k (some s,a) ∧
        treeBackup ρ v k H s.length (some s) a < treeScore ρ v k (some s,a) := by
  intro A _ _ d ρ v hv H s k a hh _ hk ha
  have hne : a ≠ k := fun e => ha (e.symm ▸ hk)
  have hn : treeNext k (some s) a = some (a :: s) := by simp [treeNext,ha,hne]
  have hu := off_path_upper hv (a::s) k (List.mem_cons_of_mem _ hk)
  rw [List.length_cons] at hu
  have hl := (abs_le.mp (competitor_abs hv s k a hne)).1
  simp only [treeBackup,treeMean,if_neg hh.ne,hn,reduceCtorEq,or_false,neg_div]
  refine ⟨by linarith only [hu],hl,?_⟩
  linarith only [hu,hl,decay_pos hv.1 (s.length+1)]

theorem backup_failure :
  let s : List (Fin 2) := [0]
  let q := treeScore (1/6) testPair 0
  separated (1/6) testPair ∧ s.Nodup ∧ s.length+1 < 3 ∧
    treeNext 0 (some s) 1 = some [1,0] ∧ treeBackup (1/6) testPair 0 3 1 (some s) 1 = -1/4 ∧
    q (some s,1) = 1/9 := by
  intro s q
  have he : treeNext 0 (some s) 1 = some [1,0] := by norm_num [treeNext,s]
  have hz : envelope q (some [1,0]) = 0 := by
    have h : (fun a => q (some [1,0],a)) = fun _ => 0 := by
      funext a
      change testPair 0 ⬝ᵥ carryVec (1/6) testPair (a::[1,0]) = 0
      have ha : a ∈ ([1,0] : List (Fin 2)) := by fin_cases a <;> norm_num
      rw [carryVec,if_pos ha,dotProduct_zero]
    unfold envelope
    rw [h,ciSup_const]
  refine ⟨test_separated,by simp [s],by simp [s],he,?_,?_⟩
  · change treeBackup (1/6) testPair 0 3 1 (some s) 1 = -1/4
    dsimp only [q] at hz
    have hn : treeNext 0 (some s) 1 ≠ none := by rw [he]; simp
    rw [treeBackup,treeMean,if_neg (not_or.mpr ⟨by decide,hn⟩),if_neg (by decide : 1+1 ≠ (3:ℕ)),he,hz]
    norm_num [decay]
  · have ht := score_failure
    dsimp only at ht
    exact ht.2.2.2.2.2.1

theorem live_value {A : Type*} [DecidableEq A] [Finite A] {d : ℕ} {ρ : ℝ} {v : A → Fin d → ℝ}
    (hv : separated ρ v) (h : ℕ) (k : A) (s : Option (List A)) (hs : live k h s) :
    envelope (treeScore ρ v k) s = treeScore ρ v k (s,k) := by
  letI : Nonempty A := ⟨k⟩
  unfold envelope
  refine le_antisymm (ciSup_le fun a => ?_) (le_ciSup (Set.finite_range (fun a => treeScore ρ v k (s,a))).bddAbove k)
  cases s with
  | none => simp [treeScore,table,treeFeature]
  | some l =>
    by_cases he : a = k
    · exact le_of_eq (by rw [he])
    obtain ⟨_,hn,hk⟩ := hs
    exact ((greedy_margins ρ v hv (l.length+1) l k (Nat.lt_succ_self _) hn hk).2.2 a he).le

theorem live_next {A : Type*} [DecidableEq A] (h : ℕ) (k a : A) (s : Option (List A))
    (hs : live k h s) : live k (h+1) (treeNext k s a) := by
  cases s with
  | none => trivial
  | some l =>
    obtain ⟨he,hn,hk⟩ := hs
    rw [treeNext]
    split
    · trivial
    next h' =>
      obtain ⟨ha,hak⟩ := not_or.mp h'
      exact ⟨by simp [he],List.nodup_cons.mpr ⟨ha,hn⟩,by simp [Ne.symm hak,hk]⟩

theorem live_backup :
  ∀ {A : Type*} [DecidableEq A] [Finite A] {d : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ),
    separated ρ v → ∀ (H h : ℕ) (k : A) (s : Option (List A)) (a : A),
      h < H → live k h s →
      live k (h+1) (treeNext k s a) ∧
        treeScore ρ v k (s,a) = treeBackup ρ v k H h s a ∧
        envelope (treeScore ρ v k) s = treeScore ρ v k (s,k) := by
  intro A _ _ d ρ v hv H h k s a _ hs
  have hn := live_next h k a s hs
  refine ⟨hn,?_,live_value hv h k s hs⟩
  by_cases ht : h+1 = H
  · simp [treeBackup,treeMean,ht]
  rw [treeBackup,treeMean,if_neg ht,live_value hv _ k _ hn]
  by_cases he : treeNext k s a = none
  · simp [he,treeScore,table,treeFeature]
  rw [if_neg (not_or.mpr ⟨ht,he⟩)]
  cases s with
  | none => exact (he rfl).elim
  | some l =>
    have h' : ¬(a ∈ l ∨ a = k) := fun h0 => he (by simp [treeNext,h0])
    have hnext : treeNext k (some l) a = some (a::l) := by simp only [treeNext,if_neg h']
    rw [hnext] at hn ⊢
    obtain ⟨hl,_,hk⟩ := hn
    rw [special_score hv _ k hk,hl]
    change v k ⬝ᵥ carryVec ρ v (a::l) = _
    ring

end BanditRLProof.LinearTree

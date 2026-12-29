import BanditRLProof.RL.CommonTree
/-!
Agarwal et al., June 27, 2026, Appendix B, pp. 202–205. Keep the printed transitions and change only the necessary means.
The error bounds concern individual mean answers on the common layered query domain.
-/

open Matrix BanditRLProof.FixedRegression BanditRLProof.StageControl
noncomputable section
namespace BanditRLProof.LinearTree

/-- Second repair. Keep the successor and subtract its continuation value from the current score. -/
def adjustedMean {A : Type*} [DecidableEq A] {d : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ)
    (k : A) (H h : ℕ) (s : Option (List A)) (a : A) : ℝ :=
  treeScore ρ v k (s,a) -
    if h+1 = H then 0 else envelope (treeScore ρ v k) (treeNext k s a)

theorem listed_next {A : Type*} [DecidableEq A] (h : ℕ) (k a : A) (s : Option (List A))
    (hs : listed h s) : listed (h+1) (treeNext k s a) := by
  cases s with
  | none => trivial
  | some l =>
    obtain ⟨he,hn⟩ := hs
    rw [treeNext]
    split
    · trivial
    next h' => exact ⟨by simp [he],List.nodup_cons.mpr ⟨(not_or.mp h').1,hn⟩⟩

theorem change_bounds :
  ∀ {A : Type*} [DecidableEq A] [Finite A] {d : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ),
    separated ρ v → ∀ (H : ℕ) (s : List A) (k a : A),
      s.length+1 < H → s.Nodup → k ∈ s → a ∉ s →
      let Δ := adjustedMean ρ v k H s.length (some s) a - treeMean ρ v k H s.length (some s) a
      decay ρ (s.length+1) / 4 ≤ Δ ∧ Δ ≤ 3 * decay ρ (s.length+1) / 2 := by
  intro A _ _ d ρ v hv H s k a hh hs hk ha Δ
  have hne : a ≠ k := fun e => ha (e.symm ▸ hk)
  have he : treeNext k (some s) a = some (a::s) := by simp [treeNext,ha,hne]
  have hn : 0 ≤ envelope (treeScore ρ v k) (some (a::s)) := by
    unfold envelope
    have h := le_ciSup (Set.finite_range (fun b => treeScore ρ v k (some (a::s),b))).bddAbove k
    rwa [repeated_score ρ v _ k k (List.mem_cons_of_mem a hk)] at h
  have hu := off_path_upper hv (a::s) k (List.mem_cons_of_mem _ hk)
  have hb := abs_le.mp (competitor_abs hv s k a hne)
  rw [List.length_cons] at hu
  dsimp only [Δ]
  rw [adjustedMean,if_neg hh.ne,treeMean,if_neg (not_or.mpr ⟨hh.ne,by rw [he];simp⟩),he]
  constructor <;> linarith only [hn,hu,hb.1,hb.2]

theorem adjusted_equation :
  ∀ {A : Type*} [DecidableEq A] [Finite A] {d : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ),
    separated ρ v → ∀ (H h : ℕ) (k : A) (s : Option (List A)) (a : A),
      h < H → listed h s →
      listed (h+1) (treeNext k s a) ∧
      (treeScore ρ v k (s,a) = adjustedMean ρ v k H h s a +
        if h+1 = H then 0 else envelope (treeScore ρ v k) (treeNext k s a)) ∧
      (adjustedMean ρ v k H h s a = treeMean ρ v k H h s a ↔
        h+1 = H ∨ k ∉ s.getD [] ∨ a ∈ s.getD []) := by
  intro A _ _ d ρ v hv H h k s a hh hs
  letI : Nonempty A := ⟨k⟩
  refine ⟨listed_next h k a s hs,by simp [adjustedMean],?_⟩
  by_cases ht : h+1 = H
  · simp [adjustedMean,treeMean,ht]
  by_cases hk : k ∈ s.getD []
  · cases s with
    | none => simp at hk
    | some l =>
      obtain ⟨rfl,hl⟩ := hs
      change k ∈ l at hk
      by_cases ha : a ∈ l
      · have he : treeNext k (some l) a = none := by simp [treeNext,ha]
        simp [he,adjustedMean,treeMean,terminal_max,ha,ht]
      · have hlow := (change_bounds ρ v hv H l k a (by omega) hl hk ha).1
        have hne := ne_of_gt (sub_pos.mp ((div_pos (decay_pos hv.1 _) (by norm_num) : 0 < decay ρ (l.length+1)/4).trans_le hlow))
        simp [hne,ht,hk,ha]
  · have hl := (live_iff k h s).mpr ⟨hs,hk⟩
    have he := (live_backup ρ v hv H h k s a hh hl).2.1
    rw [treeBackup] at he
    rw [adjustedMean,he,add_sub_cancel_right]
    simp [hk]

theorem reference_gap :
  ∀ {A : Type*} [DecidableEq A] [Finite A] {d : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ),
    separated ρ v → ∀ (H h : ℕ) (k : A) (s : Option (List A)) (a : A),
      h < H → listed h s → a ≠ k →
      treeNext k s a = referenceNext s a ∧
        |adjustedMean ρ v k H h s a - referenceMean ρ H h s a| ≤
          if h+1 = H then decay ρ H / 2
          else if k ∈ s.getD [] then 3 * decay ρ (h+1) / 2 else 0 := by
  intro A _ _ d ρ v hv H h k s a hh hs ha
  letI : Nonempty A := ⟨k⟩
  have he : treeNext k s a = referenceNext s a := by
    cases s <;> simp [treeNext,referenceNext,ha]
  refine ⟨he,?_⟩
  by_cases hk : k ∈ s.getD []
  case neg =>
    have he' := (adjusted_equation ρ v hv H h k s a hh hs).2.2.mpr (.inr (.inl hk))
    have hq := (quiet_query ρ v hv H h k s a hh hs (by simp [hk,Ne.symm ha])).2
    simpa only [he',completeMean,if_neg hk] using hq
  cases s with
  | none => simp at hk
  | some l =>
    change k ∈ l at hk
    obtain ⟨hl,hn⟩ := hs
    subst h
    by_cases ht : l.length+1 = H
    · simp only [adjustedMean,referenceMean,ht,true_or,if_true,sub_zero]
      simpa only [ht] using competitor_abs hv l k a ha
    simp only [if_neg ht,Option.getD_some,hk,if_true]
    by_cases hr : a ∈ l
    · have hp : 0 < decay ρ (l.length+1) := decay_pos hv.1 _
      simp [adjustedMean,referenceMean,treeNext,referenceNext,ht,hr,
        repeated_score ρ v l k a hr,terminal_max]
      linarith only [hp]
    have hn' : referenceNext (some l) a ≠ none := by simp [referenceNext,hr]
    have h := change_bounds ρ v hv H l k a (by omega) hn hk hr
    have ht' := not_or.mpr ⟨ht,hn'⟩
    dsimp only at h
    rw [treeMean,he,if_neg ht'] at h
    rw [referenceMean,if_neg ht',abs_of_nonneg ((div_pos (decay_pos hv.1 _)
      (by norm_num) : 0 < decay ρ (l.length+1)/4).le.trans h.1)]
    exact h.2

theorem depth_bound :
  ∀ {A : Type*} [DecidableEq A] [Finite A] {d : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ),
    separated ρ v → ∀ (H h m : ℕ) (k : A) (s : Option (List A)) (a : A),
      m ≤ H → h < H → listed h s → a ≠ k →
      (h+1 < m → k ∉ s.getD []) →
      |adjustedMean ρ v k H h s a - referenceMean ρ H h s a| ≤
        3/2 * (1/2:ℝ)^m := by
  intro A _ _ d ρ v hv H h m k s a hm hh hs ha hk
  have hd : ∀ t, m ≤ t → decay ρ t ≤ (1/2:ℝ)^m := by
    intro t ht
    exact (pow_le_pow_left₀ (by linarith [hv.1] : 0 ≤ 3*ρ)
      (by linarith [hv.2.1] : 3*ρ ≤ 1/2) t).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) ht)
  refine (reference_gap ρ v hv H h k s a hh hs ha).2.trans ?_
  split
  · linarith [hd H hm, decay_pos hv.1 H]
  split
  next hmem => linarith [hd (h+1) (le_of_not_gt (fun he => hk he hmem))]
  · positivity

end BanditRLProof.LinearTree

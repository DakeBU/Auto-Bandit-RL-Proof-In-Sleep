import BanditRLProof.RL.EpisodeLog

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 73-77.
Recover the required state, policy, action and next-cell identities for the generated record.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

theorem earlier_record {S A H K : ℕ} [NeZero A] (s₀ : Fin S)
    (D : (ℕ → ℕ → Fin S) → (ℕ → ℕ → Fin A) → ℕ → ℕ → Fin S → Fin A)
    (ω : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S)) (k : ℕ) (hk : k ≤ K) :
    let r := recordEpisodes s₀ D ω K
    let old := recordEpisodes s₀ D ω k
    pastAgrees H k old.1 old.2 r.1 r.2 := by
  intro r old j hj l _
  obtain ⟨he,ha⟩ := earlier_log s₀ D ω K j k hj hk
  exact ⟨congrFun he.symm l,congrFun ha.symm l,congrFun he.symm (l+1)⟩

theorem generated_pair {S A H K : ℕ} [NeZero A] (s₀ : Fin S)
    (D : (ℕ → ℕ → Fin S) → (ℕ → ℕ → Fin A) → ℕ → ℕ → Fin S → Fin A)
    (ω : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S))
    (hc : ∀ k < K, ∀ x a y b, pastAgrees H k x a y b → ∀ h < H, D x a k h = D y b k h)
    (k : ℕ) (hk : k < K) (h : ℕ) (hh : h < H) :
    let r := recordEpisodes s₀ D ω K
    r.1 k 0 = s₀ ∧ r.2 k h = D r.1 r.2 k h (r.1 k h) := by
  intro r
  let old := recordEpisodes s₀ D ω k
  let π := D old.1 old.2 k
  let y := recordPath s₀ ω old.1 old.2 k π
  have he : r.1 k = y := (written_episode s₀ D ω k hk).1
  have ha : r.2 k = (fun j => π j (y j)) := (written_episode s₀ D ω k hk).2
  have hp : π h = D r.1 r.2 k h :=
    hc k hk _ _ _ _ (earlier_record s₀ D ω k hk.le) h hh
  rw [he,ha]
  exact ⟨by simp only [y,recordPath],congrFun hp (y h)⟩

theorem generated_read {S A H K : ℕ} [NeZero A] (s₀ : Fin S)
    (D : (ℕ → ℕ → Fin S) → (ℕ → ℕ → Fin A) → ℕ → ℕ → Fin S → Fin A)
    (ω : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S))
    (k : Fin K) (h : Fin H) :
    let r := recordEpisodes s₀ D ω K
    r.1 k.val (h.val+1) = ω (rowAddress r.1 r.2 k h) := by
  intro r
  let old := recordEpisodes s₀ D ω k.val
  let π := D old.1 old.2 k.val
  let y := recordPath s₀ ω old.1 old.2 k.val π
  let p := (y h.val,π h.val (y h.val))
  have he : r.1 k.val = y := (written_episode s₀ D ω k.val k.isLt).1
  have ha : r.2 k.val = (fun j => π j (y j)) := (written_episode s₀ D ω k.val k.isLt).2
  have c := (counts_agree old.1 old.2 r.1 r.2 h.val k.val h.isLt
    (earlier_record s₀ D ω k.val k.isLt.le) p).1
  have pair : (r.1 k.val h.val,r.2 k.val h.val) = p := by rw [he,ha]
  have e : rowAddress r.1 r.2 k h =
      (h,p,⟨stageVisits old.1 old.2 h.val k.val p,lt_of_le_of_lt
        (stage_visits_le old.1 old.2 h.val k.val p) k.isLt⟩) := by
    refine Prod.ext rfl (Prod.ext pair (Fin.ext ?_))
    change stageVisits r.1 r.2 h.val k.val (r.1 k.val h.val,r.2 k.val h.val) = _
    rw [pair]
    exact c.symm
  rw [e,he]
  exact record_path_step s₀ ω old.1 old.2 π k h

theorem generated_table {S A H K : ℕ} [NeZero A] (s₀ : Fin S)
    (D : (ℕ → ℕ → Fin S) → (ℕ → ℕ → Fin A) → ℕ → ℕ → Fin S → Fin A)
    (hc : ∀ k < K, ∀ x a y b, pastAgrees H k x a y b → ∀ h < H, D x a k h = D y b k h) :
    let r := fun ω : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) => recordEpisodes s₀ D ω K
    tableExecution s₀ (fun ω => (r ω).1) (fun ω => (r ω).2) (fun ω => D (r ω).1 (r ω).2) := by
  intro r k
  refine ⟨?_,?_,?_⟩
  · intro ω
    have he := (written_episode s₀ D ω k.val k.isLt).1
    change (recordEpisodes s₀ D ω K).1 k.val 0 = _
    rw [he,recordPath]
  · intro ω v hp
    exact hc k.val k.isLt _ _ _ _ hp
  · intro ω h
    exact ⟨(generated_pair s₀ D ω hc k.val k.isLt h.val h.isLt).2,generated_read s₀ D ω k h⟩

end BanditRLProof.RL.TabularExploration

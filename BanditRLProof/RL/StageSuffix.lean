import BanditRLProof.RL.StageDates

/-!
Agarwal et al., June 27, 2026, p. 15, Section 1.3.3.
The source specifies a backward scan. Compare its greedy choices with
those from an evaluated suffix. Simultaneous updates of all dates are
a separate convention and can require multiple sweeps.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace BanditRLProof.StageControl
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (H : ℕ)

def greedyTail (k : ℕ) (f : ℕ → S → A) (hf : ∀ h, Measurable (f h))
    (g : ℕ → S → A) : Prop :=
  ∀ h < H, H - h ≤ k → ∀ p s a,
    runQ (reverseData M H) (dated H f hf) (H-h) p (s,a) ≤
    runQ (reverseData M H) (dated H f hf) (H-h) p (s,g h s)

def topTail (k : ℕ) (f : ℕ → S → A) : Prop :=
  ∀ h < H, H - h ≤ k → ∀ s a, atStage M H h (s,a) ≤ atStage M H h (s,f h s)

def tailTables (k : ℕ) (f : ℕ → S → A) (hf : ∀ h, Measurable (f h)) : Prop :=
  ∀ h ≤ H, ∀ p,
    (H-h ≤ k+1 → ∀ x, runQ (reverseData M H) (dated H f hf) (H-h) p x = atStage M H h x) ∧
    (H-h ≤ k → ∀ s, runV (reverseData M H) (dated H f hf) (H-h) p s = envelope (atStage M H h) s)

/-- Evaluation of a dated deterministic rule integrates a point mass. -/
theorem dated_value (f : ℕ → S → A) (hf : ∀ h, Measurable (f h))
    (h : ℕ) (hh : h < H) (p : Past S A) (s : S) :
    runV (reverseData M H) (dated H f hf) (H-h) p s =
    runQ (reverseData M H) (dated H f hf) (H-h) p (s,f h s) := by
  have hm : Measurable (fun b => runQ (reverseData M H) (dated H f hf) (H-h) p (s,b)) :=
    (policy_bounds (reverseData M H) (dated H f hf) (H-h)).1.1.comp
      (measurable_const.prodMk measurable_prodMk_left)
  simp only [runV,dated,byState,Kernel.deterministic_apply,show H-1-(H-h-1) = h by omega]
  exact integral_dirac' _ _ hm.stronglyMeasurable

/-- On the last k dates the policy has the Bellman state values. Forced pairs agree one date earlier. -/
theorem tail_exact [Nonempty A] (k : ℕ)
    (f : ℕ → S → A) (hf : ∀ h, Measurable (f h))
    (hg : greedyTail M H k f hf f ∨ topTail M H k f) :
    tailTables M H k f hf := by
  let B := reverseData M H
  let ρ := dated H f hf
  have step (h : ℕ) (hh : h < H)
      (ih : ∀ p s, runV B ρ (H-(h+1)) p s = envelope (atStage M H (h+1)) s)
      (p : Past S A) (x : S × A) :
      runQ B ρ (H-h) p x = atStage M H h x := by
    rw [(switch_seed M H).2.1 h hh,show H-h = H-(h+1)+1 by omega,runQ_step]
    simp only [ih]
    simp only [B,reverseData,show H-1-(H-(h+1)) = h by omega]
  have V (n : ℕ) (hn : n ≤ k) (h : ℕ) (hh : h ≤ H) (eq : H-h = n) :
      ∀ p s, runV B ρ (H-h) p s = envelope (atStage M H h) s := by
    induction n generalizing h with
    | zero =>
      intro p s
      simp [atStage,eq,runV,runQ,envelope,bell]
    | succ n ih =>
      intro p s
      have lt : h < H := by omega
      have q := step h lt (ih (by omega) (h+1) lt (by omega)) p
      have best (a) : atStage M H h (s,a) ≤ atStage M H h (s,f h s) := by
        rcases hg with hg|hg
        · rw [← q,← q]
          exact hg h lt (by omega) p s a
        · exact hg h lt (by omega) s a
      change runV (reverseData M H) (dated H f hf) (H-h) p s = _
      rw [dated_value M H f hf h lt]
      refine (q (s,f h s)).trans (le_antisymm ?_ (ciSup_le best))
      exact le_ciSup (f := fun a => atStage M H h (s,a))
        ⟨atStage M H h (s,f h s),Set.forall_mem_range.mpr best⟩ (f h s)
  intro h hh p
  refine ⟨?_,fun hn => V _ hn h hh rfl p⟩
  intro hn x
  rcases hh.eq_or_lt with e|lt
  · subst h
    simp [atStage,runQ,bell]
  exact step h lt (V _ (by omega : H-(h+1) ≤ k) (h+1) lt rfl) p x

/-- Greediness against the already chosen continuation is equivalent to Bellman greediness. -/
theorem self_iff [Nonempty A] (k : ℕ) (f : ℕ → S → A) (hf : ∀ h, Measurable (f h)) :
    greedyTail M H k f hf f ↔ topTail M H k f := by
  constructor
  · intro hg h hh hn s a
    let p : Past S A := fun _ => Sum.inl ()
    have hq := (tail_exact M H k f hf (.inl hg) h hh.le p).1 (by omega)
    rw [← hq,← hq]
    exact hg h hh hn p s a
  · intro hg h hh hn p s a
    have hq := (tail_exact M H k f hf (.inr hg) h hh.le p).1 (by omega)
    rw [hq,hq]
    exact hg h hh hn s a

/-- Every simultaneous improvement extends the guaranteed suffix by one date. -/
theorem sweep_tail [Nonempty A] (hH : 0 < H)
    (f : ℕ → ℕ → S → A) (hf : ∀ j h, Measurable (f j h))
    (hg : ∀ j, greedyTail M H H (f j) (hf j) (f (j+1))) :
    (∀ j, topTail M H j (f j) ∧ tailTables M H j (f j) (hf j)) ∧
      ((∀ h ≤ H, Measurable (envelope (atStage M H h))) →
        ∀ j ≥ H, achieves M H (f j) (hf j)) := by
  have top (j) : topTail M H j (f j) := by
    induction j with
    | zero => intro h hh hn; omega
    | succ j ih =>
      intro h hh hn s a
      let p : Past S A := fun _ => Sum.inl ()
      have eq := (tail_exact M H j (f j) (hf j) (.inr ih) h hh.le p).1 hn
      rw [← eq,← eq]
      exact hg j h hh (Nat.sub_le _ _) p s a
  refine ⟨fun j => ⟨top j,tail_exact M H j (f j) (hf j) (.inr (top j))⟩,?_⟩
  intro hm j hj
  exact greedy_dates M H hH hm (f j) (hf j) fun h hh => top j h hh (by omega)

/-- For finite actions a measurable self-greedy policy exists and every such policy is optimal. -/
theorem finite_self [Nonempty A] [Finite A] (hH : 0 < H) :
    (∃ (f : ℕ → S → A) (hf : ∀ h, Measurable (f h)), greedyTail M H H f hf f) ∧
    ∀ (f : ℕ → S → A) (hf : ∀ h, Measurable (f h)),
      greedyTail M H H f hf f → achieves M H f hf := by
  obtain ⟨_,⟨f,hf,ht⟩,ho⟩ := finite_dates M H hH
  refine ⟨⟨f,hf,(self_iff M H H f hf).mpr (fun h hh _ => ht h hh)⟩,?_⟩
  intro g hgm hg
  exact ho g hgm fun h hh => (self_iff M H H g hgm).mp hg h hh (Nat.sub_le _ _)

end BanditRLProof.StageControl

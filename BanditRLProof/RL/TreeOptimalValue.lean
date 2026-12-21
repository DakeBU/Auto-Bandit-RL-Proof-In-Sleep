import BanditRLProof.RL.AdjustedTree
import BanditRLProof.RL.FiniteHorizonOptimality
/-!
Agarwal et al., June 27, 2026, Appendix B, pp. 202–205. Optimal values for the second repair at the listed dates.
The model uses signed means. It does not model a noisy transcript.
-/

open BanditRLProof.FiniteHorizonRL BanditRLProof.StageControl
noncomputable section
namespace BanditRLProof.LinearTree

open Matrix MeasureTheory ProbabilityTheory

/-- Finite paths without duplicates and one absorbing state. -/
abbrev PathState (A : Type*) := Option {l : List A // l.Nodup}

/-- Read the underlying optional history. -/
def view {A : Type*} (s : PathState A) := s.map Subtype.val

/-- Register a legal history and send an invalid history to the absorbing state. -/
def encode {A : Type*} [DecidableEq A] : Option (List A) → PathState A
  | none => none
  | some l => if h : l.Nodup then some ⟨l,h⟩ else none

/-- Original transition on the finite path space. -/
def pathNext {A : Type*} [DecidableEq A] (k : A) (s : PathState A) (a : A) :=
  encode (treeNext k (view s) a)

/-- Finite-horizon model with deterministic transitions and the second repaired mean. -/
def adjustedMDP {A : Type*} [DecidableEq A] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace (PathState A)]
    [MeasurableSingletonClass (PathState A)]
    {d : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ) (k : A) (H : ℕ) : MDP (PathState A) A where
  horizon := H
  transition := Kernel.deterministic (fun z : PathState A × A => pathNext k z.1 z.2)
    (measurable_of_finite _)
  transition_isMarkov := by infer_instance
  reward s a := adjustedMean ρ v k H ((view s).getD []).length (view s) a
  measurable_reward := measurable_of_finite _

theorem view_next {A : Type*} [DecidableEq A] (k a : A) (h : ℕ)
    (s : PathState A) (hs : listed h (view s)) :
    view (pathNext k s a) = treeNext k (view s) a := by
  have hn := listed_next h k a (view s) hs
  unfold pathNext
  cases he : treeNext k (view s) a with
  | none => rfl
  | some l =>
    rw [he] at hn
    simp [view,encode,hn.2]

theorem path_backup {A : Type*} [DecidableEq A] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace (PathState A)]
    [MeasurableSingletonClass (PathState A)]
    {d : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ) (k : A) (H h : ℕ)
    (s : PathState A) (hs : listed h (view s)) (a : A) (f : PathState A → ℝ) :
    (adjustedMDP ρ v k H).bellmanQ f s a =
      adjustedMean ρ v k H h (view s) a + f (pathNext k s a) := by
  letI : Nonempty A := ⟨k⟩
  rw [MDP.bellmanQ, MDP.transitionValue]
  simp only [adjustedMDP, Kernel.deterministic_apply, integral_dirac]
  cases s with
  | none => simp [view,adjustedMean,treeNext,terminal_max]
  | some l =>
    have hl : l.val.length = h := hs.1
    simp [view,hl]

theorem optimal_scores :
  ∀ {A : Type*} [DecidableEq A] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace (PathState A)]
    [MeasurableSingletonClass (PathState A)] [Nonempty A]
    {d : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ), separated ρ v →
    ∀ (k : A) (H h : ℕ) (hh : h < H) (s : PathState A), listed h (view s) →
      let M := adjustedMDP ρ v k H
      M.optimalValueAt h hh.le s = envelope (treeScore ρ v k) (view s) ∧
      ∀ a, M.bellmanQ (M.optimalValueAt (h+1) hh) s a = treeScore ρ v k (view s,a) := by
  intro A _ _ _ _ _ _ _ d ρ v hv k H h hh s hs M
  generalize hn : H - h = n
  induction n generalizing h s with
  | zero => omega
  | succ n ih =>
    have hq : ∀ a, M.bellmanQ (M.optimalValueAt (h+1) hh) s a = treeScore ρ v k (view s,a) := by
      intro a
      refine (path_backup ρ v k H h s hs a (M.optimalValueAt (h+1) hh)).trans ?_
      obtain ⟨hnx,he,_⟩ := adjusted_equation ρ v hv H h k (view s) a hh hs
      refine Eq.trans (congrArg (adjustedMean ρ v k H h (view s) a + ·) ?_) he.symm
      split
      next ht =>
        have hz : ∀ (t : ℕ) (ht' : t ≤ M.horizon), t = M.horizon →
            M.optimalValueAt t ht' = fun _ => 0 := by
          rintro t _ rfl
          exact M.optimalValueAt_horizon
        exact congrFun (hz (h+1) hh ht) _
      next ht =>
        rw [← view_next k a h s hs] at hnx ⊢
        exact (ih (h+1) (by omega) (pathNext k s a) hnx (by omega)).1
    refine ⟨?_,hq⟩
    rw [M.optimalValueAt_bellman h hh]
    unfold envelope
    refine le_antisymm ?_ (ciSup_le fun a => ?_)
    · rw [MDP.optimalBellman,hq]
      exact le_ciSup (Set.finite_range (fun a => treeScore ρ v k (view s,a))).bddAbove _
    · rw [← hq]
      exact M.bellmanQ_le_optimalBellman _ _ _

theorem root_scores :
  ∀ {A : Type*} [DecidableEq A] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace (PathState A)]
    [MeasurableSingletonClass (PathState A)] [Nonempty A]
    {d : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ), separated ρ v →
    ∀ (k : A) (H : ℕ) (hh : 0 < H),
      let M := adjustedMDP ρ v k H
      let s : PathState A := some ⟨[],List.nodup_nil⟩
      let q := M.bellmanQ (M.optimalValueAt 1 hh) s
      M.optimalValueAt 0 hh.le s = 1 ∧ q k = 1 ∧ ∀ a, a ≠ k → |q a| ≤ ρ := by
  intro A _ _ _ _ _ _ _ d ρ v hv k H hh M s q
  obtain ⟨he,hq⟩ := optimal_scores ρ v hv k H 0 hh s ⟨rfl,List.nodup_nil⟩
  have hroot : ∀ a, treeScore ρ v k (view s,a) = v k ⬝ᵥ v a := by
    intro a
    simp [s,view,treeScore,FixedRegression.table,treeFeature,carryVec,decay]
  refine ⟨?_,?_,?_⟩
  · rw [he,live_value hv 0 k (view s) (by simp [live,s,view]),hroot,hv.2.2.1]
  · exact (hq k).trans ((hroot k).trans (hv.2.2.1 k))
  · intro a ha
    dsimp only [q,M]
    rw [hq,hroot]
    exact hv.2.2.2 k a (Ne.symm ha)

end BanditRLProof.LinearTree

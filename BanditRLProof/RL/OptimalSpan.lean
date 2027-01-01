import BanditRLProof.RL.OfflineEvaluation
/-!
Agarwal et al., June 27, 2026, Assumption 3.9, printed p. 45.
Finite actions identify the recursive table with an attained optimum.
The algebraic implication from closure applies to the recursion alone
for general actions. A two-state example separates the hypotheses.
-/

open Matrix MeasureTheory ProbabilityTheory BanditRLProof.StageControl
namespace BanditRLProof.FixedRegression
section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d : ℕ}

/-- At each decision date a single coefficient represents the entire optimal recursion table. -/
def optimalSpan (M : Model S A) (H : ℕ) (φ : S × A → Fin d → ℝ) : Prop :=
  ∀ h < H, ∃ w, ∀ z, atStage M H h z = table φ w z

end

section
/-- In finite action models the recursive table gives an attained optimum even off the path. -/
theorem optimal_meaning :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A] [Finite A] {d : ℕ}
    (M : Model S A) (H : ℕ) (φ : S × A → Fin d → ℝ),
    optimalSpan M H φ ↔
      ∀ h < H, ∃ w, ∀ p z, IsGreatest
        (Set.range fun π => runQ (reverseData M H) π (H-h) p z) (table φ w z) := by
  intro S A _ _ _ _ d M H φ
  have hm (h : ℕ) (hh : h < H) (p : Past S A) (z : S × A) :
      IsGreatest (Set.range fun π => runQ (reverseData M H) π (H-h) p z) (atStage M H h z) := by
    obtain ⟨_,⟨f,hf,hg⟩,ha⟩ := finite_dates M H (by omega)
    exact ((ha f hf hg h hh.le p).1 z).1
  constructor
  · intro hs h hh
    obtain ⟨w,hw⟩ := hs h hh
    exact ⟨w,fun p z => hw z ▸ hm h hh p z⟩
  · intro hs h hh
    obtain ⟨w,hw⟩ := hs h hh
    let p : Past S A := fun _ => Sum.inl ()
    exact ⟨w,fun z => (hm h hh p z).unique (hw p z)⟩

/-- The zero terminal table and closure give one witness at every date by backward induction. -/
theorem closure_span :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A] {d : ℕ}
    (M : Model S A) (H : ℕ) (φ : S × A → Fin d → ℝ),
    closedBackups M H φ → optimalSpan M H φ := by
  intro S A _ _ _ d M H φ hc
  suffices h : ∀ h ≤ H, ∃ w, ∀ z, atStage M H h z = table φ w z from
    fun i hi => h i hi.le
  intro h hh
  induction hh using Nat.decreasingInduction with
  | self =>
    exact ⟨0,fun z => by rw [(switch_seed M H).1];simp [table]⟩
  | of_succ h hh ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨u,hu⟩ := hc h hh w
    refine ⟨u,fun z => ?_⟩
    rw [(switch_seed M H).2.1 h hh z,funext hw]
    exact (hu z).symm
end

section
/-- The scalar feature distinguishes two states but forces their predictions into a fixed ratio. -/
noncomputable def scalarPair (z : Bool × Unit) : Fin 1 → ℝ :=
  fun _ => if z.1 then 1 else 1/2

/-- Both states lead to the lower-feature state. Only the first decision pays. -/
noncomputable def resetPair : Model Bool Unit where
  P _ := Kernel.deterministic (fun _ => false) measurable_const
  prob _ := inferInstance
  r h z := if h = 0 then scalarPair z 0 else 0
  meas _ := measurable_of_finite _
  bounds h z := by
    rcases z with ⟨b,_⟩
    by_cases hh : h = 0 <;> cases b <;> norm_num [scalarPair,hh]

/-- The first true table equals the feature, and the last is zero. -/
theorem pair_tables (z : Bool × Unit) :
    atStage resetPair 2 0 z = scalarPair z 0 ∧ atStage resetPair 2 1 z = 0 := by
  simp [atStage,reverseData,bell,resetPair,envelope]

/-- Backing up coefficient one shifts both predictions by one half, breaking the ratio. -/
theorem pair_shift :
    ¬ ∃ w, ∀ z, table scalarPair w z =
      backup (resetPair.P 0) (resetPair.r 0) (fun y => scalarPair (y,()) 0) z := by
  rintro ⟨w,hw⟩
  have hp := hw (true,())
  have hq := hw (false,())
  norm_num [backup,resetPair,table,dotProduct,scalarPair,Kernel.deterministic_apply] at hp hq
  linarith

/-- The same two-date model separates optimal realizability from both closure assumptions. -/
theorem span_gap :
  ∃ (M : Model Bool Unit) (φ : Bool × Unit → Fin 1 → ℝ),
    Measurable φ ∧ (∀ z, φ z 0 ∈ Set.Icc (1/2 : ℝ) 1) ∧
    (∀ z, 0 < atStage M 2 0 z) ∧ optimalSpan M 2 φ ∧
    ¬ closedBackups M 2 φ ∧ ¬ completeFor M 2 φ (fun _ _ => ()) := by
  refine ⟨resetPair,scalarPair,measurable_of_finite _,?_,?_,?_,?_,?_⟩
  · rintro ⟨b,_⟩
    cases b <;> norm_num [scalarPair]
  · rintro ⟨b,_⟩
    rw [(pair_tables _).1]
    cases b <;> norm_num [scalarPair]
  · intro h hh
    interval_cases h
    · exact ⟨1,fun z => by simp [(pair_tables z).1,table,dotProduct]⟩
    · exact ⟨0,fun z => by simp [(pair_tables z).2,table]⟩
  · intro hc
    obtain ⟨w,hw⟩ := hc 0 (by decide) 1
    apply pair_shift
    refine ⟨w,fun z => ?_⟩
    rw [table,hw]
    simp [backup,envelope,table,dotProduct]
  · intro hc
    obtain ⟨w,hw⟩ := hc 0 (by decide) 1
    apply pair_shift
    refine ⟨w,fun z => ?_⟩
    rw [table,hw]
    simp [backup,policyRead,table,dotProduct]
end

end BanditRLProof.FixedRegression

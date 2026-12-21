import BanditRLProof.RL.TreeIdentification
import BanditRLProof.RL.TreeQueryBound
/-!
Agarwal et al., June 27, 2026, Appendix B, pp. 201–206. From policy quality to identification on the adjusted tree.
Root action probabilities must be shared across keys at each internal state.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.LowerBounds BanditRLProof.FiniteHorizonRL
noncomputable section
namespace BanditRLProof.LinearTree

/-- Read the first strict majority in a list, with a fixed fallback. -/
def firstMajority {A : Type*} (a₀ : A) (p : A → ℝ) : List A → A
  | [] => a₀
  | a::l => if 1/2 < p a then a else firstMajority a₀ p l

/-- Reuse all queries and updates while testing a terminal event. -/
def report {A Q Y X : Type*} [MeasurableSpace A] [MeasurableSpace Q]
    [MeasurableSpace Y] [MeasurableSpace X] (D : SearchRule A Q Y X)
    (w : X → Bool) (hw : Measurable w) : SearchRule Bool Q Y X where
  ask := D.ask
  move := D.move
  guess := w
  ask_meas := D.ask_meas
  move_meas := D.move_meas
  guess_meas := hw

/-- Probability of passing the terminal test at a fixed key and starting state. -/
def acceptance {A Q Y X : Type*} [MeasurableSpace A] [MeasurableSpace Q]
    [MeasurableSpace Y] [MeasurableSpace X]
    (D : SearchRule A Q Y X) (S : A → Q → Y) (r : A → Q → ℝ) (k : A)
    (w : X → Bool) (hw : Measurable w) (n : ℕ) (x : X) :=
  recovery (report D w hw) (fun _ => S k) (fun _ => r k) true n x

theorem scan_measurable {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (a₀ : A) (p : X → A → ℝ) (hp : ∀ a, Measurable (fun x => p x a)) (l : List A) :
    Measurable (fun x => firstMajority a₀ (p x) l) := by
  induction l with
  | nil => exact measurable_const
  | cons a l ih =>
    simp only [firstMajority]
    exact Measurable.ite (measurableSet_lt measurable_const (hp a)) measurable_const ih

theorem measurable_majority :
  ∀ {A X : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace X] (a₀ : A) (p : X → A → ℝ), (∀ a, Measurable (fun x => p x a)) →
    let g := fun x => firstMajority a₀ (p x) Finset.univ.toList
    Measurable g ∧ ∀ (x : X) (μ : Measure A) [IsProbabilityMeasure μ],
      (∀ a, p x a = μ.real {a}) → ∀ k, 1/2 < p x k → g x = k := by
  intro A X _ _ _ _ a₀ p hp g
  refine ⟨scan_measurable a₀ p hp _,?_⟩
  intro x μ _ hx k hk
  letI : Nonempty A := ⟨a₀⟩
  have unique : ∀ a, 1/2 < p x a → a = k := by
    intro a h
    exact (majority_unique μ a (by rwa [← hx a])).symm.trans
      (majority_unique μ k (by rwa [← hx k]))
  suffices ∀ l, k ∈ l → firstMajority a₀ (p x) l = k from this _ (by simp)
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro h
    rw [firstMajority]
    split
    next ha => exact unique a ha
    next ha =>
      apply ih
      exact (List.mem_cons.mp h).resolve_left fun he => ha (he ▸ hk)

theorem transfer_acceptance :
  ∀ {A Q Y X : Type*} [MeasurableSpace A] [MeasurableSpace Q]
    [MeasurableSpace Y] [MeasurableSpace X] [DecidableEq A] [MeasurableSingletonClass A]
    [Finite Q] [MeasurableSingletonClass Q]
    (D : SearchRule A Q Y X) (S : A → Q → Y) (r : A → Q → ℝ)
    (k : A) (w : X → Bool) (hw : Measurable w) (g : X → A) (hg : Measurable g),
    (∀ x, w x = true → g x = k) →
    ∀ n x, acceptance D S r k w hw n x ≤
      recovery {D with guess := g, guess_meas := hg} S r k n x := by
  intro A Q Y X _ _ _ _ _ _ _ _ D S r k w hw g hg h n
  let D₀ := report D w hw
  let D₁ : SearchRule A Q Y X := {D with guess := g, guess_meas := hg}
  induction n with
  | zero =>
    intro x
    simp only [acceptance,recovery,report]
    by_cases hx : w x = true
    · simp [hx,h x hx]
    · simp [hx]
      split <;> norm_num
  | succ n ih =>
    intro x
    let u := fun z => D.move n x (S k (D.ask n x)) (r k (D.ask n x) + z)
    have hu : Measurable u := (D.move_meas n).comp
      (measurable_const.prodMk (measurable_const.prodMk (measurable_const.add measurable_id)))
    have h₀ := recovery_regular D₀ (fun _ => S k) (fun _ => r k) true n
    have h₁ := recovery_regular D₁ S r k n
    simp only [acceptance,recovery]
    exact integral_mono (unit_integrable (h₀.1.comp hu) (fun z => h₀.2 (u z)))
      (unit_integrable (h₁.1.comp hu) (fun z => h₁.2 (u z))) (fun z => ih (u z))

theorem policy_budget :
  ∀ {A : Type*} [DecidableEq A] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace (PathState A)]
    [MeasurableSingletonClass (PathState A)]
    [Nonempty A] {d H : ℕ} [MeasurableSpace (LayerQuery A H)] [MeasurableSingletonClass (LayerQuery A H)]
    {X : Type*} [MeasurableSpace X] (ρ : ℝ) (v : A → Fin d → ℝ), separated ρ v →
    ∀ (D : SearchRule A (LayerQuery A H) (PathState A) X)
      (ν : Measure X) [IsProbabilityMeasure ν] (n m : ℕ), 0 < m → m ≤ H →
      20 ≤ Fintype.card A → 2^m ≤ Fintype.card A →
      ∀ (hh : 0 < H) (π : ∀ k, X → MarkovPolicy (adjustedMDP ρ v k H))
        (p : X → A → ℝ) (w : A → X → Bool) (hw : ∀ k, Measurable (w k)),
        let s : PathState A := some ⟨[],List.nodup_nil⟩
        (∀ a, Measurable (fun x => p x a)) →
        (∀ k x a, p x a = ((π k x).actionKernel ⟨0,hh⟩ s).real {a}) →
        (∀ k x, w k x = true → (π k x).valueAt 0 hh.le s ≥
          (adjustedMDP ρ v k H).optimalValueAt 0 hh.le s - 1/20) →
        (∀ k, (1:ℝ)/10 ≤ ∫ x, acceptance D nextReply (meanReply ρ v) k (w k) (hw k) n x ∂ν) →
        2^m ≤ 40*n*m := by
  intro A _ _ _ _ _ _ _ d H _ _ X _ ρ v hv D ν _ n m hm hH hN hmN hh π p w hw s hp hc hwπ ha
  let a₀ : A := Classical.arbitrary A
  let g := fun x => firstMajority a₀ (p x) Finset.univ.toList
  have hg : Measurable g := (measurable_majority a₀ p hp).1
  let D' := {D with guess := g, guess_meas := hg}
  refine tree_budget ρ v hv D' ν n m hm hH hN hmN ?_
  intro k
  have hgood : ∀ x, w k x = true → g x = k := by
    intro x hx
    let μ := (π k x).actionKernel ⟨0,hh⟩ s
    have hk : 47/50 ≤ μ.real {k} :=
      (identify_root ρ v hv k H hh (π k x) (hwπ k x hx)).1
    refine (measurable_majority a₀ p hp).2 x μ (hc k x) k ?_
    rw [hc k x k]
    exact (by norm_num : (1:ℝ)/2 < 47/50).trans_le hk
  have hm₀ := recovery_regular (report D (w k) (hw k)) (fun _ => nextReply k)
    (fun _ => meanReply ρ v k) true n
  have hm₁ := recovery_regular D' nextReply (meanReply ρ v) k n
  exact (ha k).trans (integral_mono (unit_integrable hm₀.1 hm₀.2)
    (unit_integrable hm₁.1 hm₁.2)
    (transfer_acceptance D nextReply (meanReply ρ v) k (w k) (hw k) g hg hgood n))

end BanditRLProof.LinearTree

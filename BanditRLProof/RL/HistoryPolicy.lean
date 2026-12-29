import BanditRLProof.RL.DiscountedComparison
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
Full-history policies for the discounted model of Agarwal, Brantley, Jiang,
Kakade and Sun, Reinforcement Learning: Theory and Algorithms, 27 June 2026.
The action kernel depends on history even when the environment is Markov.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace BanditRLProof.DiscountedRL

/-- Past pairs run from newest to oldest. Rewards are determined by each pair. -/
structure Record (S A : Type*) where
  past : List (S × A)
  now : S × A

instance {S A : Type*} : MeasurableSpace (Record S A) := ⊤
instance {S A : Type*} : MeasurableSingletonClass (Record S A) := ⟨fun _ => trivial⟩
instance {S A : Type*} [Countable S] [Countable A] : Countable (Record S A) :=
  Function.Injective.countable (f := fun h : Record S A => (h.past,h.now))
    (by rintro ⟨_,_⟩ ⟨_,_⟩ h; simpa using h)

/-- A randomized rule reads the entire past and the current state. -/
abbrev Policy (S A : Type*) [MeasurableSpace A] :=
  List (S × A) → S → ProbabilityMeasure A

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
  [Countable S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]

def draw (π : Policy S A) (h : List (S × A)) : Kernel S (Record S A) where
  toFun s := (π h s : Measure A).map (fun a => (⟨h,s,a⟩ : Record S A))
  measurable' := measurable_of_countable _

instance (π : Policy S A) (h : List (S × A)) : IsMarkovKernel (draw π h) := by
  constructor
  intro s
  exact Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable

variable (P : Kernel (S × A) S) [IsMarkovKernel P]

def evolve (π : Policy S A) : Kernel (Record S A) (Record S A) where
  toFun x := (draw π (x.now :: x.past) ∘ₖ P) x.now
  measurable' := measurable_of_countable _

instance (π : Policy S A) : IsMarkovKernel (evolve P π) := by
  constructor
  intro x
  change IsProbabilityMeasure ((draw π (x.now :: x.past) ∘ₖ P) x.now)
  infer_instance

/-- Force the starting pair. The next action sees this pair, even if the policy would never select it. -/
def historyQ (π : Policy S A) (r : S × A → ℝ) (γ : ℝ) (x : S × A) : ℝ :=
  expected (evolve P π) (Measure.dirac ⟨[],x⟩) (fun z => r z.now) γ

/-- Sample the first action from the policy with empty history. -/
def historyV (π : Policy S A) (r : S × A → ℝ) (γ : ℝ) (s : S) : ℝ :=
  expected (evolve P π) (draw π [] s) (fun z => r z.now) γ

def fixedRule (f : S → A) : Policy S A := fun _ s => ⟨Measure.dirac (f s),inferInstance⟩


variable (r : S × A → ℝ) (γ : ℝ)

def topQ (x : S × A) : ℝ := ⨆ π : Policy S A, historyQ P π r γ x

def topV (s : S) : ℝ := ⨆ π : Policy S A, historyV P π r γ s

def maxValue (q : S × A → ℝ) (s : S) : ℝ := ⨆ a : A, q (s,a)

def solves (q : S × A → ℝ) : Prop :=
  ∀ x, Integrable (maxValue q) (P x) ∧
    q x = r x + γ * ∫ s, maxValue q s ∂P x

end BanditRLProof.DiscountedRL

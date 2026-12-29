import BanditRLProof.RL.HistoryPolicy
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
Finite horizon with a measurable action supremum. This is a conditional repair of
Theorem 1.9, (1.6) and (1.7) in Agarwal et al., June 27, 2026, pp. 9–10.
At source stage h put n = H - h. The n+1 step return uses reward, transition
and action kernel indexed by n. Past pairs are newest first with unused slots
padded on fresh paths. A forced start fixes a prefix and a pair even off support.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace BanditRLProof.StageControl

abbrev Past (S A : Type*) := ℕ → Unit ⊕ (S × A)

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

def push (h : Past S A) (x : S × A) : Past S A
  | 0 => Sum.inr x
  | n+1 => h n

structure Rule (S A : Type*) [MeasurableSpace S] [MeasurableSpace A] where
  law : ℕ → Kernel (Past S A × S) A
  markov : ∀ n, IsMarkovKernel (law n)

instance (π : Rule S A) (n : ℕ) : IsMarkovKernel (π.law n) := π.markov n

def byState (f : ℕ → S → A) (hf : ∀ n, Measurable (f n)) : Rule S A where
  law n := Kernel.deterministic (fun z => f n z.2) ((hf n).comp measurable_snd)
  markov _ := inferInstance

structure Model (S A : Type*) [MeasurableSpace S] [MeasurableSpace A] where
  P : ℕ → Kernel (S × A) S
  prob : ∀ n, IsMarkovKernel (P n)
  r : ℕ → S × A → ℝ
  meas : ∀ n, Measurable (r n)
  bounds : ∀ n x, r n x ∈ Set.Icc 0 1

variable (M : Model S A)

instance (n : ℕ) : IsMarkovKernel (M.P n) := M.prob n

def envelope (q : S × A → ℝ) (s : S) : ℝ := ⨆ a, q (s,a)

def bell : ℕ → S × A → ℝ
  | 0, _ => 0
  | n+1, x => M.r n x + ∫ s, envelope (bell n) s ∂M.P n x

def runQ (π : Rule S A) : ℕ → Past S A → S × A → ℝ
  | 0, _, _ => 0
  | n+1, h, x => M.r n x + ∫ s, (∫ a, runQ π n (push h x) (s,a)
      ∂π.law (n-1) (push h x,s)) ∂M.P n x

def runV (π : Rule S A) (n : ℕ) (h : Past S A) (s : S) : ℝ :=
  ∫ a, runQ M π n h (s,a) ∂π.law (n-1) (h,s)

/-- Measurable envelopes and uniformly near-greedy measurable actions through H. -/
def regular (H : ℕ) : Prop :=
  (∀ n ≤ H, Measurable (envelope (bell M n))) ∧
  ∀ ε : ℝ, 0 < ε → ∃ f : ℕ → S → A, (∀ n, Measurable (f n)) ∧
    ∀ n < H, ∀ s, envelope (bell M (n+1)) s ≤ bell M (n+1) (s,f n s) + ε

def recursion (H : ℕ) (q : ℕ → S × A → ℝ) : Prop :=
  (∀ x, q 0 x = 0) ∧
  ∀ n < H, ∀ x, q (n+1) x = M.r n x + ∫ s, envelope (q n) s ∂M.P n x

end BanditRLProof.StageControl

import BanditRLProof.RL.DiscountedOptimality
import BanditRLProof.RL.BellmanShift

open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL
noncomputable section
namespace Tests.HistCanary

def echo : Policy Bool Bool
  | [], _ => ⟨Measure.dirac false,inferInstance⟩
  | (_,a) :: _, _ => ⟨Measure.dirac a,inferInstance⟩

def pay (x : Bool × Bool) : ℝ := if x.2 then 1 else 0

def worth (y : Record Bool Bool) : ℝ := 2 * pay y.now

theorem remember (P : Kernel (Bool × Bool) Bool) [IsMarkovKernel P] (s : Bool) :
    historyV P echo pay (1/2) s = 0 ∧ historyQ P echo pay (1/2) (s,true) = 2 := by
  have hr (x) : pay x ∈ Set.Icc 0 1 := by
    unfold pay
    split <;> simp
  have hb (y) : |worth y| ≤ 2 := by
    unfold worth pay
    split <;> norm_num
  have h (z : Record Bool Bool) :
      fromPoint (evolve P echo) (fun y => pay y.now) (1/2) z = worth z := by
    refine point_eq_potential (evolve P echo) (fun y => hr y.now)
      (by norm_num) (by norm_num) hb ?_ z
    intro x
    have hi : Integrable worth (evolve P echo x) :=
      Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 2
        (Filter.Eventually.of_forall fun y => by simpa using hb y)
    have he (t : Bool) :
        (∫ y, worth y ∂draw echo (x.now :: x.past) t) = worth x := by
      change (∫ y, worth y ∂(Measure.dirac x.now.2).map
        (fun a => (⟨x.now :: x.past,t,a⟩ : Record Bool Bool))) = _
      rw [integral_map (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable, integral_dirac]
      rfl
    have hi' : (∫ y, worth y ∂evolve P echo x) = worth x := by
      exact (Kernel.integral_comp (η := draw echo (x.now :: x.past)) (κ := P)
        (a := x.now) hi).trans (by simp only [he, integral_const, probReal_univ, one_smul])
    rw [hi']
    unfold worth
    ring
  constructor
  · rw [historyV_average echo hr (by norm_num) (by norm_num)]
    simp only [h]
    change (∫ y, worth y ∂(Measure.dirac false).map
      (fun a => (⟨[],s,a⟩ : Record Bool Bool))) = _
    rw [integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable, integral_dirac]
    simp [worth,pay]
  · exact (h ⟨[],s,true⟩).trans (by simp [worth,pay])

end Tests.HistCanary

open MeasureTheory ProbabilityTheory
noncomputable section
namespace BanditRLProof.DiscountedRL
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
  [Countable S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
  {P : Kernel (S × A) S} [IsMarkovKernel P] {r : S × A → ℝ} {γ : ℝ}
  {v : S → ℝ} {q : S × A → ℝ} {f : S → A}

example [Finite S] [Nonempty A] (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (hγ : 0 ≤ γ) (hlt : γ < 1) (b : S × A → ℝ) :
    b = topQ P r γ ↔ solves P r γ b := by
  obtain ⟨C,hC⟩ := (Set.finite_range (fun x => |b x|)).bddAbove
  exact (bounded_criterion P r γ hr hγ hlt inferInstance).2.1 b
    ⟨C,fun x => hC (Set.mem_range_self x)⟩

example [Nonempty A] (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (hγ : 0 ≤ γ) (hlt : γ < 1) :
    solves P r γ (topQ P r γ) := by
  obtain ⟨v,q,f,c⟩ := candidate_exists P hr hγ hlt
  have hb := c.boundedQ
  rw [← (c.identify hr hγ hlt).1] at hb
  exact ((bounded_criterion P r γ hr hγ hlt inferInstance).2.1 _ hb).mp rfl

end BanditRLProof.DiscountedRL

namespace Tests
open BanditRLProof.DiscountedRL

theorem no_restart (P : Kernel (Bool × Bool) Bool) [IsMarkovKernel P] (s : Bool) :
    historyQ P HistCanary.echo HistCanary.pay (1/2) (s,true) ≠
      1 + (1/2 : ℝ) * historyV P HistCanary.echo HistCanary.pay (1/2) s := by
  obtain ⟨hv,hq⟩ := HistCanary.remember P s
  rw [hv,hq]
  norm_num

theorem solver_failure :
    ¬ ∀ b : ℕ × Unit → ℝ, solves ShiftExample.step (fun _ => 0) (1/2) b →
      b = topQ ShiftExample.step (fun _ => 0) (1/2) := by
  intro hf
  obtain ⟨he,_,hne,_⟩ := ShiftExample.witness
  exact hne (0,()) (congrFun (hf ShiftExample.g he) (0,()))

#print axioms HistCanary.remember
#print axioms no_restart
#print axioms solver_failure
#print axioms simultaneous
#print axioms bounded_criterion
#print axioms ShiftExample.witness
end Tests

import BanditRLProof.RL.StageSuffix
open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
noncomputable section
namespace Tests.SuffixCanary

def delayed : Model Bool Bool where
  P _ := Kernel.deterministic Prod.snd (measurable_of_countable _)
  prob _ := by infer_instance
  r h x := if h = 0 then (if x.2 then 0 else 1/4) else (if x.1 && x.2 then 1 else 0)
  meas _ := measurable_of_countable _
  bounds h x := by split_ifs <;> norm_num

def plan (a b : Bool) (h : ℕ) (_ : Bool) := if h = 0 then a else b

theorem plan_meas (a b : Bool) (h : ℕ) : Measurable (plan a b h) := measurable_of_countable _

theorem final_pay (a b : Bool) (p : Past Bool Bool) (x : Bool × Bool) :
    runQ (reverseData delayed 2) (dated 2 (plan a b) (plan_meas a b)) 1 p x =
    if x.1 && x.2 then 1 else 0 := by
  simp [runQ,reverseData,delayed]

theorem first_pay (a b : Bool) (p : Past Bool Bool) (x : Bool × Bool) :
    runQ (reverseData delayed 2) (dated 2 (plan a b) (plan_meas a b)) 2 p x =
    (if x.2 then 0 else 1/4) + (if x.2 && b then 1 else 0) := by
  have last (s : Bool) :
      runV (reverseData delayed 2) (dated 2 (plan a b) (plan_meas a b)) 1 (push p x) s =
      if s && b then 1 else 0 := by
    exact (dated_value delayed 2 (plan a b) (plan_meas a b) 1 (by decide) (push p x) s).trans
      (final_pay a b (push p x) (s,b))
  rw [runQ_step _ _ 1]
  simp only [last]
  norm_num [reverseData,delayed,Kernel.deterministic_apply,integral_dirac]

theorem delayed_choice :
    greedyTail delayed 2 2 (plan false false) (plan_meas false false) (plan false true) ∧
    greedyTail delayed 2 2 (plan false true) (plan_meas false true) (plan true true) ∧
    ¬ topTail delayed 2 2 (plan false true) ∧
    achieves delayed 2 (plan true true) (plan_meas true true) ∧
    ∀ p s, runV (reverseData delayed 2) (dated 2 (plan false true) (plan_meas false true)) 2 p s = 1/4 ∧
      runV (reverseData delayed 2) (dated 2 (plan true true) (plan_meas true true)) 2 p s = 1 := by
  have update (a b : Bool) :
      greedyTail delayed 2 2 (plan a b) (plan_meas a b) (plan b true) := by
    intro h hh _ p s u
    interval_cases h
    · change runQ _ _ 2 p (s,u) ≤ runQ _ _ 2 p (s,b)
      rw [first_pay,first_pay]
      cases u <;> cases b <;> norm_num
    · change runQ _ _ 1 p (s,u) ≤ runQ _ _ 1 p (s,true)
      rw [final_pay,final_pay]
      cases u <;> cases s <;> norm_num
  refine ⟨update false false, update false true, ?_,
    (finite_self delayed 2 (by decide)).2 _ _ (update true true),?_⟩
  · intro ht
    have h := (self_iff delayed 2 2 _ (plan_meas false true)).mpr ht
      0 (by decide) (by decide) (fun _ => Sum.inl ()) false true
    simp only [Nat.sub_zero,first_pay] at h
    norm_num [plan] at h
  · intro p s
    constructor
    · exact (dated_value delayed 2 _ (plan_meas false true) 0 (by decide) p s).trans
        ((first_pay false true p (s,false)).trans (by norm_num))
    · exact (dated_value delayed 2 _ (plan_meas true true) 0 (by decide) p s).trans
        ((first_pay true true p (s,true)).trans (by norm_num))

#print axioms delayed_choice
end Tests.SuffixCanary

import BanditRLProof.RL.PlanningDual
open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL
noncomputable section
namespace Tests.DualCanary

def stay : Kernel (Unit × Bool) Unit :=
  Kernel.deterministic Prod.fst measurable_fst
instance : IsMarkovKernel stay := by unfold stay; infer_instance
def μ := Measure.dirac ()
instance : IsProbabilityMeasure μ := by unfold μ; infer_instance
theorem one (ν : Measure Unit) [IsProbabilityMeasure ν] (s : Unit) : ν.real {s} = 1 := by
  rw [show ({s} : Set Unit) = Set.univ by ext x; simp [Subsingleton.elim x s]]
  exact probReal_univ
theorem full (s : Unit) : 0 < μ.real {s} := by rw [one]; exact zero_lt_one

def half (_ : Unit × Bool) : ℝ := 1/2
def take (a : Bool) : Unit → Bool := fun _ => a

theorem tie :
    bestTable stay 0 (1/2) μ half ∧
    ∀ a, let κ := Kernel.deterministic (take a) (measurable_of_countable _)
         stateValue stay κ 0 (1/2) = topV stay 0 (1/2) ∧
         actionValue stay κ 0 (1/2) = topQ stay 0 (1/2) ∧
         ¬ normalized half κ ∧ planMass stay (1/2) μ κ ≠ half := by
  have hd : bestTable stay 0 (1/2) μ half := by
    refine ⟨⟨fun x => by norm_num [half],?_⟩,fun _ _ => by simp [score]⟩
    rintro ⟨⟩
    norm_num [visits,incoming,one,
      Fintype.sum_prod_type,Fintype.sum_bool,half]
  refine ⟨hd,?_⟩
  intro a κ
  have hr (x : Unit × Bool) : (0 : Unit × Bool → ℝ) x ∈ Set.Icc 0 1 := by simp
  have h := recover_optimal stay (γ := 1/2) hr (by norm_num) (by norm_num) μ full half hd
  have he := h.2.2.2.2 (take a) (fun _ _ => le_rfl)
  have hn : ¬ normalized half κ := by
    intro hp
    have hh := hp () a (by norm_num [visits,Fintype.sum_bool,half])
    norm_num [visits,Fintype.sum_bool,half,κ,Kernel.deterministic_apply,take,Measure.real] at hh
  refine ⟨he.1,he.2.1,hn,?_⟩
  intro heq
  apply hn
  rw [← heq]
  exact deterministic_rows stay (by norm_num) (by norm_num) μ (take a)

def win (x : Unit × Bool) : ℝ := if x.2 then 1 else 0

theorem forced_loss :
    bestTable stay win 0 μ win ∧ (∀ e, bestTable stay win 0 μ e → e = win) ∧
    topQ stay win 0 ((),false) = 0 ∧ topQ stay win 0 ((),true) = 1 := by
  have hw (x : Unit × Bool) : win x ∈ Set.Icc 0 1 := by
    unfold win
    split <;> simp
  have mass (e) (h : inPoly stay 0 μ e) : e ((),false) + e ((),true) = 1 := by
    simpa [visits,one,add_comm] using h.2 ()
  have value (e) : score win 0 e = e ((),true) := by
    simp [score,Fintype.sum_prod_type,win]
  have hd : bestTable stay win 0 μ win := by
    refine ⟨⟨fun x => (hw x).1,?_⟩,?_⟩
    · rintro ⟨⟩
      simp [visits,one,win]
    · intro e he
      rw [value,value,show win ((),true) = 1 by rfl]
      linarith [mass e he,he.1 ((),false)]
  refine ⟨hd,?_,?_⟩
  · intro e he
    have h := he.2 win hd.1
    rw [value,value,show win ((),true) = 1 by rfl] at h
    funext x
    rcases x with ⟨⟨⟩,a⟩
    cases a <;> simp [win] <;> linarith [mass e he.1,he.1.1 ((),false)]
  · have h := recover_optimal stay hw le_rfl zero_lt_one μ full win hd
    obtain ⟨π,hπ,hp⟩ := h.2.1
    rw [← (h.2.2.1 π hp).2.2]
    simp [(stationary_consistency stay π hw le_rfl zero_lt_one).2,win]

#print axioms tie
#print axioms forced_loss
end Tests.DualCanary

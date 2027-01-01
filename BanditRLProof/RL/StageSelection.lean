import BanditRLProof.RL.StageOptimality

/-! Sufficient conditions for measurable approximation and exact attainment. -/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace BanditRLProof.StageControl
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
  (M : Model S A) (π : Rule S A)

theorem measurable_choice [Countable A] [Nonempty A] (p : S → A → Prop)
    (hm : ∀ a, MeasurableSet {s | p s a}) (hp : ∀ s, ∃ a, p s a) :
    ∃ f : S → A, Measurable f ∧ ∀ s, p s (f s) := by
  classical
  obtain ⟨e,he⟩ := exists_surjective_nat A
  have h (s : S) : ∃ j, p s (e j) := by
    obtain ⟨a,ha⟩ := hp s
    obtain ⟨j,rfl⟩ := he a
    exact ⟨j,ha⟩
  exact ⟨fun s => e (Nat.find (h s)),
    (measurable_of_countable e).comp (measurable_find h (fun j => hm (e j))),
    fun s => Nat.find_spec (h s)⟩

omit [MeasurableSpace S] [MeasurableSpace A] in
theorem exists_close [Nonempty A] (q : S × A → ℝ) (s : S) {δ : ℝ} (hd : 0 < δ) :
    ∃ a, envelope q s ≤ q (s,a) + δ := by
  by_contra! h
  have hu : envelope q s ≤ envelope q s - δ :=
    ciSup_le fun a => by linarith [h a]
  linarith

theorem measurable_envelope [Countable A] {q : S × A → ℝ} (hq : Measurable q) :
    Measurable (envelope q) :=
  Measurable.iSup (f := fun a s => q (s,a)) (fun _ => hq.comp measurable_prodMk_right)

theorem measurable_bell [Countable A] (n : ℕ) : Measurable (bell M n) := by
  induction n with
  | zero => simp only [bell]; exact measurable_const
  | succ n ih =>
    have hi := ((measurable_envelope ih).stronglyMeasurable.integral_kernel (κ := M.P n)).measurable
    exact (M.meas n).add hi

end BanditRLProof.StageControl

open MeasureTheory ProbabilityTheory
noncomputable section
namespace BanditRLProof.StageControl
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
  (M : Model S A) (π : Rule S A)

theorem countable_actions [Nonempty A] [Countable A] (H : ℕ) : regular M H := by
  refine ⟨fun n _ => measurable_envelope (measurable_bell M n),?_⟩
  intro δ hd
  have pick (n : ℕ) := measurable_choice (S := S) (A := A)
    (fun s a => envelope (bell M (n+1)) s ≤ bell M (n+1) (s,a) + δ)
    (fun a => measurableSet_le (measurable_envelope (measurable_bell M (n+1)))
      (((measurable_bell M (n+1)).comp measurable_prodMk_right).add measurable_const))
    (fun s => exists_close _ s hd)
  choose f hf hg using pick
  exact ⟨f,hf,fun n _ => hg n⟩

theorem countable_states [Nonempty A] [Countable S] [MeasurableSingletonClass S] (H : ℕ) :
    regular M H := by
  refine ⟨fun _ _ => measurable_of_countable _,?_⟩
  intro δ hd
  choose f hf using fun (n : ℕ) (s : S) => exists_close (bell M (n+1)) s hd
  exact ⟨f,fun _ => measurable_of_countable _,fun n _ => hf n⟩

theorem finite_selector [Nonempty A] [Finite A] :
    ∃ f : ℕ → S → A, (∀ n, Measurable (f n)) ∧
      ∀ n s a, bell M (n+1) (s,a) ≤ bell M (n+1) (s,f n s) := by
  letI := Fintype.ofFinite A
  have pick (n : ℕ) : ∃ f : S → A, Measurable f ∧
      ∀ s a, bell M (n+1) (s,a) ≤ bell M (n+1) (s,f s) := by
    apply measurable_choice (fun s b => ∀ a, bell M (n+1) (s,a) ≤ bell M (n+1) (s,b))
    · intro b
      rw [Set.setOf_forall]
      exact MeasurableSet.iInter fun a => measurableSet_le
        ((measurable_bell M (n+1)).comp measurable_prodMk_right)
        ((measurable_bell M (n+1)).comp measurable_prodMk_right)
    · intro s
      obtain ⟨b,_,hb⟩ := Finset.exists_max_image Finset.univ
        (fun a => bell M (n+1) (s,a)) Finset.univ_nonempty
      exact ⟨b,fun a => hb a (Finset.mem_univ a)⟩
  choose f hf hg using pick
  exact ⟨f,hf,hg⟩

end BanditRLProof.StageControl

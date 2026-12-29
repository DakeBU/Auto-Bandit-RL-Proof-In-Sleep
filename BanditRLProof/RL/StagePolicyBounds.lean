import BanditRLProof.RL.StageModel

/-! Integrability and domination for arbitrary randomized history policies. -/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace BanditRLProof.StageControl
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
  (M : Model S A) (π : Rule S A)

theorem finite_mean {X : Type*} [MeasurableSpace X] {g : X → ℝ} {B : ℝ}
    (hg : Measurable g) (hb : ∀ x, g x ∈ Set.Icc 0 B)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    Integrable g μ ∧ (∫ x, g x ∂μ) ∈ Set.Icc 0 B := by
  have hi : Integrable g μ := by
    apply Integrable.of_bound hg.aestronglyMeasurable B
    filter_upwards with x
    rw [Real.norm_of_nonneg (hb x).1]
    exact (hb x).2
  refine ⟨hi,integral_nonneg fun x => (hb x).1,?_⟩
  simpa using integral_mono hi (integrable_const B) (fun x => (hb x).2)

theorem runQ_step (n : ℕ) (h : Past S A) (x : S × A) :
    runQ M π (n+1) h x = M.r n x + ∫ s, runV M π n (push h x) s ∂M.P n x := by
  rw [runQ]
  rfl

theorem push_meas : Measurable (fun z : Past S A × (S × A) => push z.1 z.2) := by
  apply measurable_pi_lambda
  rintro (_ | n)
  · exact measurable_inr.comp measurable_snd
  · exact (measurable_pi_apply n).comp measurable_fst

theorem policy_bounds (n : ℕ) :
    (Measurable (Function.uncurry (runQ M π n)) ∧
      ∀ h x, runQ M π n h x ∈ Set.Icc 0 (n:ℝ)) ∧
    (Measurable (Function.uncurry (runV M π n)) ∧
      ∀ h s, runV M π n h s ∈ Set.Icc 0 (n:ℝ)) := by
  have lift (k : ℕ) (hq : Measurable (Function.uncurry (runQ M π k)))
      (hb : ∀ h x, runQ M π k h x ∈ Set.Icc 0 (k:ℝ)) :
      Measurable (Function.uncurry (runV M π k)) ∧
      ∀ h s, runV M π k h s ∈ Set.Icc 0 (k:ℝ) := by
    constructor
    · have hm : Measurable (fun z : (Past S A × S) × A => runQ M π k z.1.1 (z.1.2,z.2)) :=
        hq.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      exact (hm.stronglyMeasurable.integral_kernel_prod_right'
        (κ := π.law (k-1))).measurable
    · intro h s
      have hm : Measurable (fun a => runQ M π k h (s,a)) :=
        hq.comp (measurable_const.prodMk measurable_prodMk_left)
      exact (finite_mean hm (fun a => hb h (s,a)) (π.law (k-1) (h,s))).2
  induction n with
  | zero =>
    have hm : Measurable (Function.uncurry (runQ M π 0)) := by
      simp only [runQ]
      exact measurable_const
    have hb : ∀ h x, runQ M π 0 h x ∈ Set.Icc 0 ((0:ℕ):ℝ) := by simp [runQ]
    exact ⟨⟨hm,hb⟩,lift 0 hm hb⟩
  | succ n ih =>
    obtain ⟨hv,hb⟩ := ih.2
    have hm : Measurable (Function.uncurry (runQ M π (n+1))) := by
      have hi : Measurable (fun z : (Past S A × (S × A)) × S =>
          runV M π n (push z.1.1 z.1.2) z.2) :=
        hv.comp ((push_meas.comp measurable_fst).prodMk measurable_snd)
      have ht := (hi.stronglyMeasurable.integral_kernel_prod_right'
        (κ := (M.P n).comap (@Prod.snd (Past S A) (S × A)) measurable_snd)).measurable
      simpa only [Function.uncurry,runQ_step,Kernel.comap_apply,Function.comp_def] using
        ((M.meas n).comp (@measurable_snd (Past S A) (S × A) _ _)).add ht
    have hq (h : Past S A) (x : S × A) :
        runQ M π (n+1) h x ∈ Set.Icc 0 ((n+1:ℕ):ℝ) := by
      have hi := (finite_mean (g := runV M π n (push h x))
        (hv.comp measurable_prodMk_left) (hb (push h x)) (M.P n x)).2
      rw [runQ_step,Nat.cast_succ]
      exact ⟨add_nonneg (M.bounds n x).1 hi.1,
        (add_le_add (M.bounds n x).2 hi.2).trans_eq (add_comm _ _)⟩
    exact ⟨⟨hm,hq⟩,lift _ hm hq⟩

end BanditRLProof.StageControl

open MeasureTheory ProbabilityTheory
noncomputable section
namespace BanditRLProof.StageControl
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
  (M : Model S A) (π : Rule S A)

variable [Nonempty A] {H : ℕ}

omit [MeasurableSpace S] [MeasurableSpace A] in
theorem envelope_bounds {q : S × A → ℝ} {C : ℝ} (hq : ∀ x, q x ∈ Set.Icc 0 C)
    (s : S) : envelope q s ∈ Set.Icc 0 C ∧ ∀ a, q (s,a) ≤ envelope q s := by
  have hb : BddAbove (Set.range fun a => q (s,a)) :=
    ⟨C,by rintro _ ⟨a,rfl⟩; exact (hq _).2⟩
  have ha (a : A) : q (s,a) ≤ envelope q s := le_ciSup hb a
  obtain ⟨a⟩ := ‹Nonempty A›
  exact ⟨⟨(hq (s,a)).1.trans (ha a),ciSup_le fun b => (hq (s,b)).2⟩,ha⟩

theorem bell_bounds (hr : regular M H) (n : ℕ) (hn : n ≤ H) :
    ∀ x, bell M n x ∈ Set.Icc 0 (n:ℝ) := by
  induction n with
  | zero => simp [bell]
  | succ n ih =>
    intro x
    have h := Nat.le_of_succ_le hn
    have hi := (finite_mean (hr.1 n h)
      (fun s => (envelope_bounds (ih h) s).1) (M.P n x)).2
    rw [bell,Nat.cast_succ]
    exact ⟨add_nonneg (M.bounds n x).1 hi.1,
      (add_le_add (M.bounds n x).2 hi.2).trans_eq (add_comm _ _)⟩

omit [Nonempty A] in
theorem runV_int (n : ℕ) (h : Past S A) (μ : Measure S) [IsProbabilityMeasure μ] :
    Integrable (runV M π n h) μ := by
  obtain ⟨hm,hb⟩ := (policy_bounds M π n).2
  exact (finite_mean (g := runV M π n h) (hm.comp measurable_prodMk_left) (hb h) μ).1

theorem envelope_int (hr : regular M H) (n : ℕ) (hn : n ≤ H)
    (μ : Measure S) [IsProbabilityMeasure μ] : Integrable (envelope (bell M n)) μ :=
  (finite_mean (hr.1 n hn) (fun s => (envelope_bounds (bell_bounds M hr n hn) s).1) μ).1

theorem policy_upper (hr : regular M H) (n : ℕ) (hn : n ≤ H) :
    (∀ h x, runQ M π n h x ≤ bell M n x) ∧
    (∀ h s, runV M π n h s ≤ envelope (bell M n) s) := by
  have lift (k : ℕ) (hk : k ≤ H) (hu : ∀ h x, runQ M π k h x ≤ bell M k x)
      (h : Past S A) (s : S) : runV M π k h s ≤ envelope (bell M k) s := by
    obtain ⟨hm,hb⟩ := (policy_bounds M π k).1
    have hi : Integrable (fun a => runQ M π k h (s,a)) (π.law (k-1) (h,s)) :=
      (finite_mean (g := fun a => runQ M π k h (s,a))
        (hm.comp (measurable_const.prodMk measurable_prodMk_left))
        (fun a => hb h (s,a)) _).1
    have ha := (envelope_bounds (bell_bounds M hr k hk) s).2
    simpa only [integral_const,probReal_univ,one_smul,runV] using
      integral_mono hi (integrable_const (envelope (bell M k) s))
        (fun a => (hu h (s,a)).trans (ha a))
  induction n with
  | zero =>
    have hu : ∀ h x, runQ M π 0 h x ≤ bell M 0 x := by simp [runQ,bell]
    exact ⟨hu,lift 0 hn hu⟩
  | succ n ih =>
    have h := Nat.le_of_succ_le hn
    have hu (a : Past S A) (x : S × A) : runQ M π (n+1) a x ≤ bell M (n+1) x := by
      rw [runQ_step,bell]
      exact add_le_add le_rfl (integral_mono (runV_int M π n (push a x) _)
        (envelope_int M hr n h _) ((ih h).2 (push a x)))
    exact ⟨hu,lift _ hn hu⟩

end BanditRLProof.StageControl

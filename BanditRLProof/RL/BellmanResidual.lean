import BanditRLProof.RL.StageSuffix
/-!
Agarwal et al., June 27, 2026, Lemma 3.3, p. 40.
Compare the estimated table directly to both the optimal recursion and
the actual returns of the greedy rule. Each comparison accumulates only
one residual per remaining stage. No feature model is needed here.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace BanditRLProof.StageControl

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {M : Model S A} {H : ℕ} {η : ℝ} {Q : ℕ → S × A → ℝ}

/-- The new error costs one local residual plus the previous envelope error. -/
theorem residual_step {q r z B : ℝ} {f g : S → ℝ} (μ : Measure S) [IsProbabilityMeasure μ]
    (hf : Measurable f) (hg : Integrable g μ)
    (h : ∀ s, |f s - g s| ≤ B)
    (hq : |q - (r + ∫ s, f s ∂μ)| ≤ η) (hz : z = r + ∫ s, g s ∂μ) :
    |q-z| ≤ B + η := by
  have hi : Integrable (fun s => f s - g s) μ :=
    Integrable.of_bound (hf.aestronglyMeasurable.sub hg.1) B
      (Filter.Eventually.of_forall fun s => by simpa using h s)
  have hfi : Integrable f μ := by
    simpa only [sub_add_cancel] using
      (show Integrable ((f - g) + g) μ from hi.add hg)
  have hd := norm_integral_le_of_norm_le_const (μ := μ) (f := fun s => f s - g s)
    (C := B) (Filter.Eventually.of_forall fun s => by simpa using h s)
  rw [integral_sub hfi hg,Real.norm_eq_abs,probReal_univ,mul_one] at hd
  rw [abs_le] at hq hd ⊢
  constructor <;> linarith

omit [MeasurableSpace S] [MeasurableSpace A] in
/-- Uniform action errors control the difference of the two suprema without requiring attainment. -/
theorem sup_error [Nonempty A] {q b : S × A → ℝ} {B D : ℝ}
    (hb : ∀ x, b x ∈ Set.Icc 0 D) (h : ∀ x, |q x - b x| ≤ B) (s : S) :
    |envelope q s - envelope b s| ≤ B := by
  have upper (a : A) : q (s,a) ≤ envelope b s + B := by
    linarith only [(abs_le.mp (h (s,a))).2,(envelope_bounds hb s).2 a]
  have bound : BddAbove (Set.range fun a => q (s,a)) :=
    ⟨_,by rintro _ ⟨a,rfl⟩;exact upper a⟩
  have lower : envelope b s ≤ envelope q s + B := by
    refine ciSup_le fun a => ?_
    have e : q (s,a) ≤ envelope q s := le_ciSup bound a
    linarith only [e,(abs_le.mp (h (s,a))).1]
  have t : envelope q s ≤ envelope b s + B := ciSup_le upper
  rw [abs_le]
  constructor <;> linarith

end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {M : Model S A} {H : ℕ} {η : ℝ} {Q : ℕ → S × A → ℝ}

/-- Both the optimal action and state value comparisons lose one residual per remaining date. -/
theorem opt_residual [Nonempty A] (hr : regular (reverseData M H) H)
    (hm : ∀ h ≤ H, Measurable (envelope (Q h)))
    (hz : ∀ x, Q H x = 0)
    (he : ∀ h < H, ∀ x,
      |Q h x - (M.r h x + ∫ s, envelope (Q (h+1)) s ∂M.P h x)| ≤ η)
    (h : ℕ) (hh : h ≤ H) :
    (∀ x, |Q h x - atStage M H h x| ≤ ((H-h:ℕ):ℝ)*η) ∧
    ∀ s, |envelope (Q h) s - envelope (atStage M H h) s| ≤ ((H-h:ℕ):ℝ)*η := by
  induction hh using Nat.decreasingInduction with
  | self =>
    have e : Q H = fun _ => 0 := funext hz
    simp [e,atStage,bell]
  | of_succ h hh ih =>
    have ht : h < H := by omega
    have err (x : S × A) : |Q h x - atStage M H h x| ≤ ((H-h:ℕ):ℝ)*η := by
      have hi := envelope_int (reverseData M H) hr (H-(h+1)) (by omega) (M.P h x)
      have r := residual_step (M.P h x) (hm (h+1) hh) hi ih.2 (he h ht x)
        ((switch_seed M H).2.1 h ht x)
      rw [show H-h = (H-(h+1))+1 by omega,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact r
    exact ⟨err,sup_error (bell_bounds (reverseData M H) hr (H-h) (by omega)) err⟩

end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {M : Model S A} {H : ℕ} {η : ℝ} {Q : ℕ → S × A → ℝ}

/-- A measurable greedy policy tracks the estimated envelope within the sum of residual bounds. -/
theorem greedy_residual [Nonempty A]
    (hm : ∀ h ≤ H, Measurable (envelope (Q h)))
    (hz : ∀ x, Q H x = 0)
    (he : ∀ h < H, ∀ x,
      |Q h x - (M.r h x + ∫ s, envelope (Q (h+1)) s ∂M.P h x)| ≤ η)
    (f : ℕ → S → A) (hf : ∀ h, Measurable (f h))
    (hfq : ∀ h < H, ∀ s a, Q h (s,a) ≤ Q h (s,f h s))
    (h : ℕ) (hh : h ≤ H) :
    ∀ p s, |envelope (Q h) s -
      runV (reverseData M H) (dated H f hf) (H-h) p s| ≤ ((H-h:ℕ):ℝ)*η := by
  induction hh using Nat.decreasingInduction with
  | self =>
    have e : Q H = fun _ => 0 := funext hz
    simp [e,runV,runQ,envelope]
  | of_succ h hh ih =>
    intro p s
    have ht : h < H := by omega
    let x := (s,f h s)
    let π := dated H f hf
    have eq : envelope (Q h) s = Q h x := by
      have bd : BddAbove (Set.range fun a => Q h (s,a)) :=
        ⟨_,by rintro _ ⟨a,rfl⟩; exact hfq h ht s a⟩
      exact le_antisymm (ciSup_le (hfq h ht s)) (le_ciSup bd (f h s))
    have hstep : runQ (reverseData M H) π (H-h) p x =
        M.r h x + ∫ y, runV (reverseData M H) π (H-(h+1)) (push p x) y ∂M.P h x := by
      rw [show H-h = H-(h+1)+1 by omega,runQ_step]
      simp only [reverseData,show H-1-(H-(h+1)) = h by omega]
    have hi := runV_int (reverseData M H) π (H-(h+1)) (push p x) (M.P h x)
    have r := residual_step (M.P h x) (hm (h+1) hh) hi (ih (push p x)) (he h ht x) hstep
    rw [eq,dated_value M H f hf h ht p s]
    have e : ((H-h:ℕ):ℝ) = ((H-(h+1):ℕ):ℝ)+1 := by exact_mod_cast (show H-h = H-(h+1)+1 by omega)
    rw [e,add_mul,one_mul]
    exact r

end

section

/-- Lemma 3.3 and a linear horizon bound for every measurable greedy choice. -/
theorem residual_bound :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : Model S A) (H : ℕ) (η : ℝ) (Q : ℕ → S × A → ℝ),
    0 ≤ η → regular (reverseData M H) H →
    (∀ h ≤ H, Measurable (envelope (Q h))) →
    (∀ x, Q H x = 0) →
    (∀ h < H, ∀ x,
      |Q h x - (M.r h x + ∫ s, envelope (Q (h+1)) s ∂M.P h x)| ≤ η) →
    (∀ h ≤ H, ∀ x, |Q h x - atStage M H h x| ≤ ((H-h:ℕ):ℝ)*η) ∧
    ∀ (f : ℕ → S → A) (hf : ∀ h, Measurable (f h)),
    (∀ h < H, ∀ s a, Q h (s,a) ≤ Q h (s,f h s)) →
    ∀ (p : Past S A) (s : S),
    let gap := envelope (atStage M H 0) s - runV (reverseData M H) (dated H f hf) H p s
    gap ≤ 2*H*η ∧ gap ≤ 2*(H:ℝ)^2*η := by
  intro S A _ _ _ M H η Q hn hr hm hz he
  have opt := opt_residual hr hm hz he
  refine ⟨fun h hh => (opt h hh).1,?_⟩
  intro f hf hg p s
  have a := (opt 0 (Nat.zero_le _)).2 s
  have b := greedy_residual hm hz he f hf hg 0 (Nat.zero_le _) p s
  simp only [Nat.sub_zero,abs_le] at a b
  have d : envelope (atStage M H 0) s - runV (reverseData M H) (dated H f hf) H p s ≤
      2*H*η := by linarith only [a.1,b.2]
  have e : (H:ℝ) ≤ (H:ℝ)^2 := by
    exact_mod_cast (show H ≤ H^2 by simpa using Nat.le_self_pow (by decide : 2 ≠ 0) H)
  exact ⟨d,d.trans (by gcongr)⟩

end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {M : Model S A} {H : ℕ} {η : ℝ} {Q : ℕ → S × A → ℝ}

/-- Measurable tables on a finite nonempty action set admit a greedy rule with the linear guarantee. -/
theorem finite_residual [Nonempty A] [Finite A] (hn : 0 ≤ η)
    (hm : ∀ h ≤ H, Measurable (Q h))
    (hz : ∀ x, Q H x = 0)
    (he : ∀ h < H, ∀ x,
      |Q h x - (M.r h x + ∫ s, envelope (Q (h+1)) s ∂M.P h x)| ≤ η) :
    ∃ f : ℕ → S → A, ∃ hf : ∀ h, Measurable (f h),
      (∀ h < H, ∀ s a, Q h (s,a) ≤ Q h (s,f h s)) ∧
      ∀ (p : Past S A) (s : S),
        envelope (atStage M H 0) s - runV (reverseData M H) (dated H f hf) H p s ≤ 2*H*η := by
  letI := Fintype.ofFinite A
  have pick (h : ℕ) : ∃ f : S → A, Measurable f ∧
      (h < H → ∀ s a, Q h (s,a) ≤ Q h (s,f s)) := by
    by_cases hh : h < H
    · have e := measurable_choice (fun s b => ∀ a, Q h (s,a) ≤ Q h (s,b))
        (by
          intro b
          rw [Set.setOf_forall]
          exact MeasurableSet.iInter fun a => measurableSet_le
            ((hm h hh.le).comp measurable_prodMk_right)
            ((hm h hh.le).comp measurable_prodMk_right))
        (by
          intro s
          obtain ⟨b,_,hb⟩ := Finset.exists_max_image Finset.univ
            (fun a => Q h (s,a)) Finset.univ_nonempty
          exact ⟨b,fun a => hb a (Finset.mem_univ a)⟩)
      obtain ⟨f,hf,hg⟩ := e
      exact ⟨f,hf,fun _ => hg⟩
    · obtain ⟨a⟩ := ‹Nonempty A›
      exact ⟨fun _ => a,measurable_const,fun h => False.elim (hh h)⟩
  choose f hf hg using pick
  refine ⟨f,hf,hg,fun p s => ?_⟩
  exact ((residual_bound M H η Q hn (countable_actions _ _)
    (fun h hh => measurable_envelope (hm h hh)) hz he).2 f hf hg p s).1

end

end BanditRLProof.StageControl

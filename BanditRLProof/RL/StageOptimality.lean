import BanditRLProof.RL.StagePolicyBounds

/-! A single near-greedy policy works for every prefix and forced start. -/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace BanditRLProof.StageControl
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
  (M : Model S A) (π : Rule S A)

variable [Nonempty A] {H : ℕ}

theorem near_greedy (hr : regular M H) {δ : ℝ} (hd : 0 ≤ δ)
    (f : ℕ → S → A) (hf : ∀ n, Measurable (f n))
    (hg : ∀ n < H, ∀ s, envelope (bell M (n+1)) s ≤ bell M (n+1) (s,f n s) + δ)
    (n : ℕ) (hn : n ≤ H) :
    (∀ h x, bell M n x ≤ runQ M (byState f hf) n h x + n * δ) ∧
    (∀ h s, envelope (bell M n) s ≤ runV M (byState f hf) n h s + n * δ) := by
  induction n with
  | zero =>
    constructor
    · simp [bell,runQ]
    · intro h s
      apply ciSup_le
      intro a
      simp [bell,runV,runQ]
  | succ n ih =>
    have h := Nat.le_of_succ_le hn
    have hq (a : Past S A) (x : S × A) :
        bell M (n+1) x ≤ runQ M (byState f hf) (n+1) a x + n * δ := by
      have hi := runV_int M (byState f hf) n (push a x) (M.P n x)
      have hj := integral_mono (envelope_int M hr n h (M.P n x))
        (hi.add (integrable_const ((n:ℝ) * δ))) ((ih h).2 (push a x))
      simp only [Pi.add_apply,integral_add hi (integrable_const _),integral_const,
        probReal_univ,one_smul] at hj
      rw [bell,runQ_step,add_assoc]
      exact add_le_add le_rfl hj
    constructor
    · intro a x
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact (hq a x).trans (le_add_of_nonneg_right hd)
    · intro a s
      have he : runV M (byState f hf) (n+1) a s =
          runQ M (byState f hf) (n+1) a (s,f n s) := by
        simp only [runV,byState,Nat.add_sub_cancel,Kernel.deterministic_apply]
        have hm : Measurable (fun b => runQ M (byState f hf) (n+1) a (s,b)) :=
          (policy_bounds M (byState f hf) (n+1)).1.1.comp
            (measurable_const.prodMk measurable_prodMk_left)
        exact integral_dirac' _ _ hm.stronglyMeasurable
      rw [he,Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact (hg n hn s).trans (add_le_add (hq a _) le_rfl)

theorem value_eq_sup {I : Type*} [Nonempty I] (g : I → ℝ) (b : ℝ)
    (hu : ∀ i, g i ≤ b) (h : ∀ ε : ℝ, 0 < ε → ∃ i, b ≤ g i + ε) : (⨆ i, g i) = b := by
  have hb : BddAbove (Set.range g) := ⟨b,by rintro _ ⟨i,rfl⟩; exact hu i⟩
  refine le_antisymm (ciSup_le hu) (le_of_forall_pos_le_add fun ε he => ?_)
  obtain ⟨i,hi⟩ := h ε he
  exact hi.trans (add_le_add (le_ciSup hb i) le_rfl)

theorem simultaneous_approx (hr : regular M H) (ε : ℝ) (he : 0 < ε) :
    ∃ f : ℕ → S → A, ∃ hf : ∀ n, Measurable (f n),
    ∀ n ≤ H, ∀ h,
      (∀ x, bell M n x ≤ runQ M (byState f hf) n h x + ε) ∧
      (∀ s, envelope (bell M n) s ≤ runV M (byState f hf) n h s + ε) := by
  let δ := ε / ((H:ℝ)+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨f,hf,hg⟩ := hr.2 δ hd
  refine ⟨f,hf,?_⟩
  intro n hn a
  have he' : (n:ℝ) * δ ≤ ε := by
    have hn' : (n:ℝ) ≤ (H:ℝ) := by exact_mod_cast hn
    unfold δ
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm ε]
    exact mul_le_mul_of_nonneg_right (by linarith) he.le
  obtain ⟨hq,hv⟩ := near_greedy M hr hd.le f hf hg n hn
  exact ⟨fun x => (hq a x).trans (add_le_add le_rfl he'),
    fun s => (hv a s).trans (add_le_add le_rfl he')⟩

end BanditRLProof.StageControl

open MeasureTheory ProbabilityTheory
noncomputable section
namespace BanditRLProof.StageControl
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
  (M : Model S A) (π : Rule S A)


/-- For positive horizon the Bellman iterates give both policy suprema.
Any measurable exact greedy selector realizes them simultaneously. -/
theorem finite_optimum (H : ℕ) :
  Nonempty A → 0 < H → regular M H →
  (∀ n ≤ H, ∀ h x, (⨆ π, runQ M π n h x) = bell M n x) ∧
  (∀ n ≤ H, ∀ h s, (⨆ π, runV M π n h s) = envelope (bell M n) s) ∧
  recursion M H (bell M) ∧
  (∀ q, recursion M H q → ∀ n ≤ H, q n = bell M n) ∧
  (∀ (f : ℕ → S → A) (hf : ∀ n, Measurable (f n)),
    (∀ n < H, ∀ s a, bell M (n+1) (s,a) ≤ bell M (n+1) (s,f n s)) →
    ∀ n ≤ H, ∀ h,
      (∀ s, runV M (byState f hf) n h s = envelope (bell M n) s) ∧
      (∀ x, runQ M (byState f hf) n h x = bell M n x)) := by
  intro ha _ hr
  letI : Nonempty A := ha
  obtain ⟨g,hg,_⟩ := hr.2 1 one_pos
  letI : Nonempty (Rule S A) := ⟨byState g hg⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro n hn h x
    refine value_eq_sup (fun ρ => runQ M ρ n h x) _
      (fun ρ => (policy_upper M ρ hr n hn).1 h x) ?_
    intro ε he
    obtain ⟨f,hf,hw⟩ := simultaneous_approx M hr ε he
    exact ⟨byState f hf,(hw n hn h).1 x⟩
  · intro n hn h s
    refine value_eq_sup (fun ρ => runV M ρ n h s) _
      (fun ρ => (policy_upper M ρ hr n hn).2 h s) ?_
    intro ε he
    obtain ⟨f,hf,hw⟩ := simultaneous_approx M hr ε he
    exact ⟨byState f hf,(hw n hn h).2 s⟩
  · exact ⟨fun x => by rw [bell],fun n _ x => by rw [bell]⟩
  · intro q hq n hn
    induction n with
    | zero => funext x; rw [hq.1,bell]
    | succ n ih =>
      funext x
      rw [hq.2 n hn,bell,ih (Nat.le_of_succ_le hn)]
  · intro f hf greedy n hn h
    have ha' (k : ℕ) (hk : k < H) (s : S) :
        envelope (bell M (k+1)) s ≤ bell M (k+1) (s,f k s) + 0 := by
      rw [add_zero]
      exact ciSup_le (greedy k hk s)
    obtain ⟨hq,hv⟩ := near_greedy M hr le_rfl f hf ha' n hn
    obtain ⟨hu,hw⟩ := policy_upper M (byState f hf) hr n hn
    exact ⟨fun s => le_antisymm (hw h s) (by simpa using hv h s),
      fun x => le_antisymm (hu h x) (by simpa using hq h x)⟩

end BanditRLProof.StageControl

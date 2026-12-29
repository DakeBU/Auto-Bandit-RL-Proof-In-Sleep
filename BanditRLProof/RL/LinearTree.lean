import BanditRLProof.RL.OptimalSpan
/-!
Agarwal et al., June 27, 2026, Appendix B, pp. 201–204. Histories are stored with the latest action first.
The score margin in Lemma B.3 requires that the distinguished action be absent.
-/

open Matrix BanditRLProof.FixedRegression
noncomputable section
namespace BanditRLProof.LinearTree

/-- Bias at depth h in the trajectory tree. -/
def decay (ρ : ℝ) (h : ℕ) : ℝ := (3 * ρ)^h

/-- Unit directions with bounded absolute cross correlations. -/
def separated {A : Type*} {d : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ) : Prop :=
  0 < ρ ∧ ρ ≤ 1/6 ∧ (∀ a, v a ⬝ᵥ v a = 1) ∧
    ∀ a b, a ≠ b → |v a ⬝ᵥ v b| ≤ ρ

/-- Feature accumulated along a reverse chronological list of actions. -/
def carryVec {A : Type*} [DecidableEq A] {d : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ) :
    List A → Fin d → ℝ
  | [] => 0
  | a :: s => if a ∈ s then 0 else
      (v a ⬝ᵥ carryVec ρ v s + decay ρ s.length) • v a

/-- The terminal feature is zero. Otherwise apply the recursive update to the chosen action. -/
def treeFeature {A : Type*} [DecidableEq A] {d : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ)
    (z : Option (List A) × A) : Fin d → ℝ :=
  match z.1 with
  | none => 0
  | some s => carryVec ρ v (z.2 :: s)

/-- Linear candidate using the direction of the distinguished action. -/
def treeScore {A : Type*} [DecidableEq A] {d : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ)
    (k : A) := table (treeFeature ρ v) (v k)

/-- Two unit directions with cross correlation one sixth. -/
def testPair (a : Fin 2) : Fin 2 → ℝ :=
  if a = 0 then ![1,0] else ![1/6, Real.sqrt 35 / 6]

theorem decay_pos {ρ : ℝ} (hρ : 0 < ρ) (t : ℕ) : 0 < decay ρ t := by
  unfold decay
  positivity

theorem decay_step (ρ : ℝ) (t : ℕ) : decay ρ (t+1) = 3 * ρ * decay ρ t := by
  rw [decay,decay,pow_succ,mul_comm]

theorem fresh_carry {A : Type*} [DecidableEq A] {d : ℕ} {ρ : ℝ} {v : A → Fin d → ℝ}
    (hv : separated ρ v) (s : List A) (b : A) (hb : s.head? ≠ some b) :
    |v b ⬝ᵥ carryVec ρ v s| ≤ decay ρ s.length / 2 := by
  induction s generalizing b with
  | nil => norm_num [carryVec,decay]
  | cons a s ih =>
    rw [carryVec]
    by_cases h : a ∈ s
    · rw [if_pos h, dotProduct_zero, abs_zero]
      exact (half_pos (decay_pos hv.1 _)).le
    have hn : b ≠ a := fun e => hb (by simp [e])
    have ht : s.head? ≠ some a := by
      cases s with
      | nil => simp
      | cons x l =>
        simp only [List.head?_cons, ne_eq, Option.some.injEq]
        exact fun e => h (by simp [e])
    have hp := decay_pos hv.1 s.length
    rw [if_neg h,dotProduct_smul,smul_eq_mul,abs_mul,List.length_cons,decay_step]
    calc
      _ ≤ (decay ρ s.length / 2 + decay ρ s.length) * ρ := by
        refine mul_le_mul ?_ (hv.2.2.2 b a hn) (abs_nonneg _) (by positivity)
        exact (abs_add_le _ _).trans (add_le_add (ih a ht) (abs_of_pos hp).le)
      _ = _ := by ring

theorem fresh_bound :
  ∀ {A : Type*} [DecidableEq A] {d : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ),
    separated ρ v → ∀ (H : ℕ) (s : List A) (a b : A),
      s.length < H → s.Nodup → a ∉ s → b ∉ a :: s →
      |v b ⬝ᵥ treeFeature ρ v (some s,a)| ≤ decay ρ (s.length+1) / 2 := by
  intro A _ d ρ v hv H s a b _ _ _ hb
  exact fresh_carry hv (a :: s) b (by simpa using (show a ≠ b from fun e => hb (by simp [e])))

theorem competitor_abs {A : Type*} [DecidableEq A] {d : ℕ} {ρ : ℝ} {v : A → Fin d → ℝ}
    (hv : separated ρ v) (s : List A) (k a : A) (h : a ≠ k) :
    |treeScore ρ v k (some s,a)| ≤ decay ρ (s.length+1) / 2 := by
  exact fresh_carry hv (a :: s) k (by simpa using h)

theorem competitor_upper {A : Type*} [DecidableEq A] {d : ℕ} {ρ : ℝ} {v : A → Fin d → ℝ}
    (hv : separated ρ v) (s : List A) (k a : A) (h : a ≠ k) :
    treeScore ρ v k (some s,a) ≤ decay ρ s.length / 4 := by
  have hu := (abs_le.mp (competitor_abs hv s k a h)).2
  rw [decay_step] at hu
  nlinarith only [hu,mul_le_mul_of_nonneg_right hv.2.1 (decay_pos hv.1 s.length).le]

theorem special_score {A : Type*} [DecidableEq A] {d : ℕ} {ρ : ℝ} {v : A → Fin d → ℝ}
    (hv : separated ρ v) (s : List A) (k : A) (hk : k ∉ s) :
    treeScore ρ v k (some s,k) = v k ⬝ᵥ carryVec ρ v s + decay ρ s.length := by
  change v k ⬝ᵥ carryVec ρ v (k::s) = _
  rw [carryVec,if_neg hk,dotProduct_smul,smul_eq_mul,hv.2.2.1,mul_one]

theorem greedy_margins :
  ∀ {A : Type*} [DecidableEq A] {d : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ),
    separated ρ v → ∀ (H : ℕ) (s : List A) (k : A),
      s.length < H → s.Nodup → k ∉ s →
      let q := treeScore ρ v k
      decay ρ s.length / 2 ≤ q (some s,k) ∧
      (∀ a, a ≠ k → q (some s,a) ≤ decay ρ s.length / 4) ∧
      ∀ a, a ≠ k → q (some s,a) < q (some s,k) := by
  intro A _ d ρ v hv H s k _ _ hk q
  have hn : s.head? ≠ some k := by
    cases s with
    | nil => simp
    | cons a l =>
      simp only [List.head?_cons, ne_eq, Option.some.injEq]
      exact fun e => hk (by simp [e])
  have hl : decay ρ s.length / 2 ≤ q (some s,k) := by
    dsimp only [q]
    rw [special_score hv s k hk]
    linarith only [(abs_le.mp (fresh_carry hv s k hn)).1]
  refine ⟨hl,competitor_upper hv s k,?_⟩
  intro a h
  exact (competitor_upper hv s k a h).trans_lt
    (lt_of_lt_of_le (by linarith only [decay_pos hv.1 s.length]) hl)

theorem test_separated : separated (1/6) testPair := by
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 35 by norm_num)
  refine ⟨by norm_num,by norm_num,?_,?_⟩
  · intro a
    fin_cases a <;> norm_num [testPair,dotProduct,Fin.sum_univ_two]
    nlinarith
  · intro a b hab
    fin_cases a <;> fin_cases b <;> norm_num [testPair,dotProduct,Fin.sum_univ_two] at *

theorem score_failure :
  let s : List (Fin 2) := [0]
  let q := treeScore (1/6) testPair 0
  separated (1/6) testPair ∧ s.Nodup ∧ s.length < 3 ∧
    q (some s,0) = 0 ∧ q (some s,0) < decay (1/6) s.length / 2 ∧
    q (some s,1) = 1/9 ∧ q (some s,0) < q (some s,1) := by
  intro s q
  refine ⟨test_separated,by simp [s],by simp [s],?_⟩
  norm_num [q,s,treeScore,table,treeFeature,carryVec,decay,testPair,dotProduct,Fin.sum_univ_two]

end BanditRLProof.LinearTree

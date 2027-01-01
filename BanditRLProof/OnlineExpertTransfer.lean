import BanditRLProof.OnlineExpertLaw

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, p. 85.
Transfer a pathwise full-information regret bound to expected regret against any fixed expert.
-/

open Finset BanditRL.OnlineGamma BanditRL.OnlineLearning

noncomputable section

namespace BanditRL.OnlineExperts

def expertBill {d : ℕ} (f : (t : ℕ) → (Fin t → Fin d) → Fin d → ℝ) :
    (T : ℕ) → (Fin T → Fin d) → ℝ :=
  Nat.rec (motive := fun n => (Fin n → Fin d) → ℝ) (fun _ => 0)
    (fun t b a => b (Fin.init a) + f t (Fin.init a) (a (Fin.last t)))

theorem expert_bill_sum {d : ℕ} (f : (t : ℕ) → (Fin t → Fin d) → Fin d → ℝ)
    (a : ℕ → Fin d) (T : ℕ) :
    expertBill f T (fun i => a i.val) =
    ∑ t ∈ range T, f t (fun i => a i.val) (a t) := by
  induction T with
  | zero => simp [expertBill]
  | succ n ih =>
    rw [sum_range_succ,← ih]
    rfl

theorem expert_equal {d T : ℕ} (x : (t : ℕ) → (Fin t → Fin d) → Fin d → ℝ)
    (f b : (t : ℕ) → (Fin t → Fin d) → Fin d → ℝ)
    (hx : ∀ t < T, ∀ h, x t h ∈ nonnegativeMassSimplex d 1)
    (he : ∀ t < T, ∀ h, (∑ j, x t h j * f t h j) = ∑ j, x t h j * b t h j) :
    (∑ a, expertWeight x T a * expertBill f T a) =
    ∑ a, expertWeight x T a * expertBill b T a := by
  induction T with
  | zero => rfl
  | succ n ih =>
    have hh := ih (fun t ht => hx t (by omega)) (fun t ht => he t (by omega))
    rw [expert_split x n (expertBill f (n+1)),expert_split x n (expertBill b (n+1))]
    have step (u : (t : ℕ) → (Fin t → Fin d) → Fin d → ℝ) (h : Fin n → Fin d) :
        (∑ j, x n h j * expertBill u (n+1) ((Fin.snoc h j : Fin (n+1) → Fin d))) =
        expertBill u n h + ∑ j, x n h j * u n h j := by
      calc
        _ = ∑ j, x n h j * (expertBill u n h + u n h j) := by
          refine sum_congr rfl fun j _ => ?_
          change x n h j * (expertBill u n (Fin.init ((Fin.snoc h j : Fin (n+1) → Fin d))) +
            u n (Fin.init ((Fin.snoc h j : Fin (n+1) → Fin d))) ((Fin.snoc h j : Fin (n+1) → Fin d) (Fin.last n))) = _
          rw [Fin.init_snoc,Fin.snoc_last]
        _ = _ := by
          simp only [mul_add,sum_add_distrib,← sum_mul,(hx n (by omega) h).2,one_mul]
    simp_rw [step,he n (by omega),mul_add,sum_add_distrib,hh]

theorem expert_randomized {d T : ℕ} (A : (t : ℕ) → (Fin t → Fin d → ℝ) → Fin d → ℝ)
    (g : (t : ℕ) → (Fin t → Fin d) → Fin d → ℝ)
    (hA : ∀ t < T, ∀ v, A t v ∈ nonnegativeMassSimplex d 1) (i : Fin d) :
    (∑ a, expertWeight (expertMix A g) T a *
      expertBill (fun t h j => g t h j - g t h i) T a) =
    ∑ a, expertWeight (expertMix A g) T a *
      expertBill (fun t h _ => (∑ j, g t h j * expertMix A g t h j) - g t h i) T a := by
  have hx : ∀ t < T, ∀ h, expertMix A g t h ∈ nonnegativeMassSimplex d 1 :=
    fun t ht _ => hA t ht _
  apply expert_equal (expertMix A g) _ _ hx
  intro t ht h
  rw [expert_average (hx t ht h) (g t h) i,← sum_mul,(hx t ht h).2,one_mul]

theorem expert_transfer {d T : ℕ} (A : (t : ℕ) → (Fin t → Fin d → ℝ) → Fin d → ℝ)
    (g : (t : ℕ) → (Fin t → Fin d) → Fin d → ℝ)
    (hA : ∀ t < T, ∀ v, A t v ∈ nonnegativeMassSimplex d 1) (i : Fin d) (B : ℝ)
    (hB : ∀ a, expertBill (fun t h _ => (∑ j, g t h j * expertMix A g t h j) - g t h i) T a ≤ B) :
    (∑ a, expertWeight (expertMix A g) T a *
      expertBill (fun t h j => g t h j - g t h i) T a) ≤ B := by
  have hx : ∀ t < T, ∀ h, expertMix A g t h ∈ nonnegativeMassSimplex d 1 :=
    fun t ht _ => hA t ht _
  obtain ⟨hp,hm⟩ := expert_law _ hx
  rw [expert_randomized A g hA i]
  apply le_trans (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hB a) (hp a))
  rw [← sum_mul,hm,one_mul]

end BanditRL.OnlineExperts

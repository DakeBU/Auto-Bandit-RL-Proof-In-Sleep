import BanditRLProof.OnlineExpertVertex

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, p. 85.
Construct the distribution of full action histories from strictly earlier observations.
-/

open Finset BanditRL.OnlineGamma BanditRL.OnlineLearning

noncomputable section

namespace BanditRL.OnlineExperts

def expertMix {d : ℕ} (A : (t : ℕ) → (Fin t → Fin d → ℝ) → Fin d → ℝ)
    (g : (t : ℕ) → (Fin t → Fin d) → Fin d → ℝ) (t : ℕ) (h : Fin t → Fin d) : Fin d → ℝ :=
  A t (fun j => g j.val (fun i => h ⟨i.val,Nat.lt_trans i.isLt j.isLt⟩))

def expertWeight {d : ℕ} (x : (t : ℕ) → (Fin t → Fin d) → Fin d → ℝ) :
    (T : ℕ) → (Fin T → Fin d) → ℝ :=
  Nat.rec (motive := fun n => (Fin n → Fin d) → ℝ) (fun _ => 1)
    (fun t w a => w (Fin.init a) * x t (Fin.init a) (a (Fin.last t)))

theorem expert_causal {d : ℕ} (A : (t : ℕ) → (Fin t → Fin d → ℝ) → Fin d → ℝ)
    (g b : (t : ℕ) → (Fin t → Fin d) → Fin d → ℝ) (t : ℕ) (h : Fin t → Fin d)
    (he : ∀ r < t, ∀ v, g r v = b r v) :
    expertMix A g t h = expertMix A b t h := by
  apply congrArg (A t)
  funext j
  exact he j.val j.isLt _

theorem expert_split {d : ℕ} (x : (t : ℕ) → (Fin t → Fin d) → Fin d → ℝ)
    (t : ℕ) (F : (Fin (t+1) → Fin d) → ℝ) :
    (∑ a, expertWeight x (t+1) a * F a) =
    ∑ h, expertWeight x t h * ∑ j, x t h j * F (Fin.snoc h j) := by
  let e := Fin.snocEquiv (fun _ : Fin (t+1) => Fin d)
  rw [← e.sum_comp (fun a => expertWeight x (t+1) a * F a),
    Fintype.sum_prod_type,Finset.sum_comm]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  change (expertWeight x t (Fin.init ((Fin.snoc h j : Fin (t+1) → Fin d))) *
    x t (Fin.init ((Fin.snoc h j : Fin (t+1) → Fin d))) ((Fin.snoc h j : Fin (t+1) → Fin d) (Fin.last t))) * F ((Fin.snoc h j : Fin (t+1) → Fin d)) = _
  rw [Fin.init_snoc,Fin.snoc_last,mul_assoc]

theorem expert_law {d T : ℕ} (x : (t : ℕ) → (Fin t → Fin d) → Fin d → ℝ)
    (hx : ∀ t < T, ∀ h, x t h ∈ nonnegativeMassSimplex d 1) :
    (∀ a, 0 ≤ expertWeight x T a) ∧ ∑ a, expertWeight x T a = 1 := by
  induction T with
  | zero =>
    constructor
    · intro a
      exact zero_le_one
    · simp [expertWeight]
  | succ n ih =>
    obtain ⟨hp,hm⟩ := ih (fun t ht => hx t (by omega))
    refine ⟨fun a => mul_nonneg (hp (Fin.init a)) ((hx n (by omega) (Fin.init a)).1 _),?_⟩
    have he := expert_split x n (fun _ => 1)
    simp only [mul_one] at he
    rw [he,← hm]
    refine sum_congr rfl fun a _ => ?_
    rw [(hx n (by omega) a).2,mul_one]

end BanditRL.OnlineExperts

import BanditRLProof.OnlineMirrorRegret
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, pp. 91–94.
Construct the finite update and prove its information order.
-/

open BanditRL.OnlineBregman BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader
open Finset

noncomputable section

namespace BanditRL.OnlineConvex

def hintedPath {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E → ℝ) (V : Set E) (x₀ : E) (η : ℕ → ℝ) (g b x : ℕ → E) (T : ℕ) : Prop :=
  x 0 = x₀ ∧ b 0 = 0 ∧ b T = 0 ∧
    ∀ t < T, x (t+1) ∈ V ∧ IsMinOn (fun y => divergence ψ y (x t) +
      η t * inner ℝ (g t - b t + b (t+1)) y) V (x (t+1))

theorem scaled_linear_choice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ : E → ℝ) (V : Set E) (x z g : E) (η : ℝ) :
    (z ∈ V ∧ IsMinOn (fun y => divergence ψ y x + η * inner ℝ g y) V z) ↔
      z ∈ mirrorCandidates ψ V 1 (η • g) x := by
  simp only [mirrorCandidates, Set.mem_setOf_eq, real_inner_smul_left,
    div_self one_ne_zero, one_mul, add_comm]

theorem hinted_path_exists {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p ψ : E → ℝ} {X V : Set E} {μ : ℝ} (m : mirrorModel p ψ X V μ)
    {x₀ : E} (h₀ : x₀ ∈ V ∩ interior X)
    (η : ℕ → ℝ) (g b : ℕ → E) (T : ℕ) (hb : b 0 = 0) (he : b T = 0) :
    ∃ x, hintedPath ψ V x₀ η g b x T := by
  let v := fun t => η t • (g t - b t + b (t+1))
  obtain ⟨x,hx⟩ := mirror_plays p ψ X V μ m x₀ h₀ (fun _ => 1) v T (fun _ _ => zero_lt_one)
  refine ⟨x,hx.1,hb,he,?_⟩
  intro t ht
  apply (scaled_linear_choice ψ V _ _ _ _).mpr
  change x (t+1) ∈ mirrorCandidates ψ V 1 (v t) (x t)
  rw [hx.2.2 t ht]
  exact rfl

theorem hinted_path_interior {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p ψ : E → ℝ} {X V : Set E} {μ : ℝ} (m : mirrorModel p ψ X V μ)
    {x₀ : E} (h₀ : x₀ ∈ V ∩ interior X)
    {η : ℕ → ℝ} {g b x : ℕ → E} {T : ℕ}
    (h : hintedPath ψ V x₀ η g b x T) :
    ∀ t ≤ T, x t ∈ V ∩ interior X := by
  intro t ht
  induction t with
  | zero => rw [h.1]; exact h₀
  | succ i ih =>
    have hi : i < T := ht
    have hz := (scaled_linear_choice ψ V _ _ _ _).mp (h.2.2.2 i hi)
    exact ⟨hz.1, step_interior m.1 (ih hi.le) zero_lt_one hz⟩

theorem hinted_path_prefix {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p ψ : E → ℝ} {X V : Set E} {μ : ℝ} (m : mirrorModel p ψ X V μ)
    {x₀ : E} (h₀ : x₀ ∈ V ∩ interior X)
    {η : ℕ → ℝ} {g b x : ℕ → E} {T : ℕ}
    (h : hintedPath ψ V x₀ η g b x T)
    {η' : ℕ → ℝ} {g' b' x' : ℕ → E} (h' : hintedPath ψ V x₀ η' g' b' x' T)
    {t : ℕ} (ht : t ≤ T)
    (he : ∀ i < t, η i = η' i) (hg : ∀ i < t, g i = g' i) (hb : ∀ i ≤ t, b i = b' i) :
    x t = x' t := by
  induction t with
  | zero => exact h.1.trans h'.1.symm
  | succ i ih =>
    have hi : i < T := ht
    have eq := ih hi.le (fun j hj => he j (by omega))
      (fun j hj => hg j (by omega)) (fun j hj => hb j (by omega))
    obtain ⟨z,_,single⟩ := step_ready p ψ X V μ m _ (hinted_path_interior m h₀ h i hi.le)
      1 zero_lt_one (η i • (g i - b i + b (i+1)))
    have hx := (scaled_linear_choice ψ V _ _ _ _).mp (h.2.2.2 i hi)
    have hx' := (scaled_linear_choice ψ V _ _ _ _).mp (h'.2.2.2 i hi)
    rw [← eq, ← he i (by omega), ← hg i (by omega), ← hb i (by omega),
      ← hb (i+1) le_rfl, single, Set.mem_singleton_iff] at hx'
    rw [single, Set.mem_singleton_iff] at hx
    exact hx.trans hx'.symm

end BanditRL.OnlineConvex

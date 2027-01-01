import BanditRLProof.OnlineExactStability
import BanditRLProof.OnlineBallLeader
import BanditRLProof.OnlineProximalLeader
import BanditRLProof.OnlineStrongConvexSupport

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 120, Algorithm 7.5 and Equation (7.9), with the bound from p. 119.
Separate the past decisions from the support selected only after each play.
-/

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineKTRate BanditRL.OnlineGradientDescent

noncomputable section

namespace BanditRL.OnlineLearning.Leader

def quadLoss {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ℕ → ℝ) (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ) (i : ℕ) (z : E) : EReal :=
  ((g i z + μ i / 2 * ‖z-x i‖^2 : ℝ) : EReal)

def quadTrace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Set E) (ψ : ℕ → E → ℝ) (ℓ : ℕ → E → EReal)
    (μ : ℕ → ℝ) (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ) (T : ℕ) : Prop :=
  play V ψ (quadLoss μ x g) x T ∧
    ∀ i < T, ∀ z, ℓ i (x i) + (g i (z-x i) : EReal) ≤ ℓ i z

theorem quad_objective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : ℕ → E → ℝ) (μ : ℕ → ℝ) (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ) (i : ℕ) (z : E) :
    obj ψ (quadLoss μ x g) i z =
      ((ψ i z + ∑ j ∈ range i, (g j z + μ j / 2 * ‖z-x j‖^2) : ℝ) : EReal) := by
  unfold obj quadLoss
  rw [EReal.coe_add,sum_cast]

theorem algorithm_7_5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Set E) (ψ : ℕ → E → ℝ) (ℓ : ℕ → E → EReal)
    (μ : ℕ → ℝ) (x : ℕ → E) (g : ℕ → E →L[ℝ] ℝ) (T : ℕ) :
    quadTrace V ψ ℓ μ x g T ↔
      ∀ i < T, x i ∈ V ∧
        IsMinOn (fun z => ψ i z + ∑ j ∈ range i, (g j z + μ j / 2 * ‖z-x j‖^2)) V (x i) ∧
        ∀ z, ℓ i (x i) + (g i (z-x i) : EReal) ≤ ℓ i z := by
  constructor
  · intro h i hi
    refine ⟨(h.1 i hi).1,?_,h.2 i hi⟩
    intro z hz
    have he := (h.1 i hi).2 z hz
    rw [quad_objective,quad_objective,EReal.coe_le_coe_iff] at he
    exact he
  · intro h
    refine ⟨?_,fun i hi => (h i hi).2.2⟩
    intro i hi
    refine ⟨(h i hi).1,fun z hz => ?_⟩
    rw [quad_objective,quad_objective,EReal.coe_le_coe_iff]
    exact (h i hi).2.1 hz

theorem quad_past {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Set E) (ψ χ : ℕ → E → ℝ) (μ ν : ℕ → ℝ) (x y : ℕ → E)
    (g k : ℕ → E →L[ℝ] ℝ) (i : ℕ) (hp : ∀ z ∈ V, ψ i z = χ i z)
    (he : ∀ j < i, μ j = ν j ∧ x j = y j ∧ g j = k j) :
    choices V ψ (quadLoss μ x g) i = choices V χ (quadLoss ν y k) i := by
  have same (z) (hz : z ∈ V) :
      obj ψ (quadLoss μ x g) i z = obj χ (quadLoss ν y k) i z := by
    unfold obj
    rw [hp z hz]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨hm,hx,hg⟩ := he j (mem_range.mp hj)
    simp only [quadLoss,hm,hx,hg]
  ext z
  refine and_congr_right fun hz => forall_congr' fun w => forall_congr' fun hw => ?_
  rw [same z hz,same w hw]

theorem quad_append {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} {ψ : ℕ → E → ℝ} {ℓ : ℕ → E → EReal} {μ : ℕ → ℝ}
    {x : ℕ → E} {g : ℕ → E →L[ℝ] ℝ} {i : ℕ} (ht : quadTrace V ψ ℓ μ x g i)
    {z : E} (hz : z ∈ choices V ψ (quadLoss μ x g) i) (L : E →L[ℝ] ℝ)
    (hL : ∀ w, ℓ i z + (L (w-z) : EReal) ≤ ℓ i w) :
    quadTrace V ψ ℓ μ (Function.update x i z) (Function.update g i L) (i+1) := by
  let y := Function.update x i z
  let k := Function.update g i L
  have hy (j) (hj : j < i) : y j = x j := Function.update_of_ne hj.ne _ _
  have hk (j) (hj : j < i) : k j = g j := Function.update_of_ne hj.ne _ _
  have hyi : y i = z := Function.update_self _ _ _
  have hki : k i = L := Function.update_self _ _ _
  change quadTrace V ψ ℓ μ y k (i+1)
  constructor
  · intro j hj
    rw [quad_past V ψ ψ μ μ y x k g j (fun _ _ => rfl)
      (fun a ha => ⟨rfl,hy a (by omega),hk a (by omega)⟩)]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hl
    · rw [hyi]
      exact hz
    · rw [hy j hl]
      exact ht.1 j hl
  · intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hl
    · rw [hyi,hki]
      exact hL
    · rw [hy j hl,hk j hl]
      exact ht.2 j hl

end BanditRL.OnlineLearning.Leader

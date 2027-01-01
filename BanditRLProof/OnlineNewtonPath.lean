import BanditRLProof.OnlineNewtonChoice

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 121, Equation (7.11).
Construct a path under point-dependent feedback and identify the true minimum of the initial penalty.
-/

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder

noncomputable section

namespace BanditRL.OnlineLearning.Leader

theorem newton_causal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) (A B : ℕ → Matrix ι ι ℝ) (x g y h : ℕ → EuclideanSpace ℝ ι) (t : ℕ)
    (he : ∀ i < t, A i = B i ∧ x i = y i ∧ g i = h i) :
    newtonPrefix ρ A x g t = newtonPrefix ρ B y h t := by
  funext z
  unfold newtonPrefix
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨ha,hx,hg⟩ := he i (mem_range.mp hi)
  rw [ha,hx,hg]

theorem newton_append {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Set (EuclideanSpace ℝ ι)) (ρ : ℝ)
    (C : ℕ → EuclideanSpace ℝ ι → Matrix ι ι ℝ) (G : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ)
    (ht : play V (fun _ => newtonPenalty ρ)
      (fun i z => (matrixModel (C i (x i)) (x i) (G i (x i)) z : EReal)) x t)
    (p : EuclideanSpace ℝ ι) (hp : p ∈ V)
    (hm : IsMinOn (newtonPrefix ρ (fun i => C i (x i)) x (fun i => G i (x i)) t) V p) :
    let y := Function.update x t p
    play V (fun _ => newtonPenalty ρ)
      (fun i z => (matrixModel (C i (y i)) (y i) (G i (y i)) z : EReal)) y (t+1) := by
  intro y i hi
  have hle : i ≤ t := Nat.le_of_lt_succ hi
  let a := fun j => C j (x j)
  let b := fun j => G j (x j)
  let u := fun j => C j (y j)
  let v := fun j => G j (y j)
  have he (j : ℕ) (hj : j < t) : y j = x j :=
    Function.update_of_ne (Nat.ne_of_lt hj) _ _
  have hf : newtonPrefix ρ u y v i = newtonPrefix ρ a x b i := by
    apply newton_causal
    intro j hj
    simp only [u,a,v,b,he j (lt_of_lt_of_le hj hle),and_self]
  apply (newton_choices V ρ u y v i (y i)).mpr
  rw [hf]
  rcases hle.eq_or_lt with rfl | hlt
  · have hy : y i = p := Function.update_self _ _ _
    rw [hy]
    exact ⟨hp,hm⟩
  · rw [he i hlt]
    exact (newton_choices V ρ a x b i (x i)).mp (ht i hlt)

theorem newton_generate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Set (EuclideanSpace ℝ ι)) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ : ℝ} (hρ : 0 < ρ)
    (C : ℕ → EuclideanSpace ℝ ι → Matrix ι ι ℝ) (G : ℕ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (T : ℕ) (hC : ∀ i < T, ∀ z ∈ V, (C i z).PosSemidef) :
    ∃ x, play V (fun _ => newtonPenalty ρ)
      (fun i z => (matrixModel (C i (x i)) (x i) (G i (x i)) z : EReal)) x T := by
  induction T with
  | zero => exact ⟨fun _ => 0,fun i hi => by omega⟩
  | succ t ih =>
    obtain ⟨x,hx⟩ := ih fun i hi => hC i (by omega)
    obtain ⟨p,⟨hp,hm⟩,_⟩ := newton_argmin V hn hc hv hρ
      (fun i => C i (x i)) x (fun i => G i (x i)) t (fun i hi => hC i (by omega) _ (hx i hi).1)
    exact ⟨_,newton_append V ρ C G x t hx p hp hm⟩

theorem newton_initial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Set (EuclideanSpace ℝ ι)) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ : ℝ} (hρ : 0 < ρ) (A : ℕ → Matrix ι ι ℝ) (x g : ℕ → EuclideanSpace ℝ ι) (T : ℕ)
    (hx : play V (fun _ => newtonPenalty ρ) (fun i z => (newtonLoss A x g i z : EReal)) x T) :
    ∃ b, IsLeast (newtonPenalty ρ '' V) b ∧ (0 < T → newtonPenalty ρ (x 0) = b) := by
  obtain ⟨p,⟨hp,hm⟩,_⟩ := newton_argmin V hn hc hv hρ A x g 0 (fun i hi => by omega)
  have hz : newtonPrefix ρ A x g 0 = newtonPenalty ρ := by
    funext z
    simp [newtonPrefix,newtonPenalty]
  rw [hz] at hm
  refine ⟨newtonPenalty ρ p,⟨⟨p,hp,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨z,hz',rfl⟩
    exact hm hz'
  · intro hT
    obtain ⟨h0,hm0⟩ := (newton_choices V ρ A x g 0 _).mp (hx 0 hT)
    rw [hz] at hm0
    exact le_antisymm (hm0 hp) (hm h0)

end BanditRL.OnlineLearning.Leader

import BanditRLProof.OnlineONSCurvature

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 122, Algorithm 7.6, Equation (7.12) and the bound before Lemma 7.29.
Recover the exact objective before each prediction and show why its minimizer depends only on the past.
-/

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder

noncomputable section

namespace BanditRL.OnlineLearning.Leader

def onsPrefix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ μ : ℝ) (x g : ℕ → EuclideanSpace ℝ ι) (t : ℕ) (z : EuclideanSpace ℝ ι) : ℝ :=
  ρ / 2 * ‖z‖^2 + ∑ i ∈ range t,
    (inner ℝ (g i) z + μ / 2 * (inner ℝ (g i) (z-x i))^2)

def onsDecisions {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Set (EuclideanSpace ℝ ι)) (ρ μ : ℝ) (x g : ℕ → EuclideanSpace ℝ ι) (T : ℕ) : Prop :=
  ∀ t < T, x t ∈ V ∧ IsMinOn (onsPrefix ρ μ x g t) V (x t)

theorem ons_objective {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) {μ : ℝ} (hμ : 0 < μ) (x g : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    onsPrefix ρ μ x g t = newtonPrefix ρ (fun i => onsIncrement μ (g i)) x g t := by
  funext z
  simp only [onsPrefix,newtonPrefix,ons_model hμ.le]

theorem ons_play {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Set (EuclideanSpace ℝ ι)) (ρ : ℝ) {μ : ℝ} (hμ : 0 < μ)
    (x g : ℕ → EuclideanSpace ℝ ι) (T : ℕ) :
    onsDecisions V ρ μ x g T ↔ play V (fun _ => newtonPenalty ρ)
      (fun i z => (newtonLoss (fun i => onsIncrement μ (g i)) x g i z : EReal)) x T := by
  unfold onsDecisions play
  refine forall_congr' fun t => forall_congr' fun _ => ?_
  rw [newton_choices,ons_objective ρ hμ]

theorem ons_argmin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Set (EuclideanSpace ℝ ι)) (hn : V.Nonempty) (hc : IsClosed V) (hv : Convex ℝ V)
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (x g : ℕ → EuclideanSpace ℝ ι) (t : ℕ) :
    ∃! z, z ∈ V ∧ IsMinOn (onsPrefix ρ μ x g t) V z := by
  rw [ons_objective ρ hμ]
  exact newton_argmin V hn hc hv hρ _ x g t (fun i _ => ons_psd hμ.le (g i))

theorem ons_causal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) {μ : ℝ} (hμ : 0 < μ) (x g y k : ℕ → EuclideanSpace ℝ ι) (t : ℕ)
    (he : ∀ i < t, x i = y i ∧ g i = k i) :
    onsPrefix ρ μ x g t = onsPrefix ρ μ y k t := by
  rw [ons_objective ρ hμ,ons_objective ρ hμ]
  apply newton_causal
  intro i hi
  obtain ⟨hx,hg⟩ := he i hi
  exact ⟨congrArg (onsIncrement μ) hg,hx,hg⟩

end BanditRL.OnlineLearning.Leader

import BanditRLProof.OnlineBoxPath

/-!
Francesco Orabona, arXiv 1912.13213v10, Section 4.2.4, pp. 40, 45–48.
Apply a history-dependent policy to the actual box decisions. The decision at time t uses no loss from t or later. The canonical policy provides a legal trace.
-/

open Set Finset BanditRL BanditRL.OnlineConvex BanditRL.OnlineSubgradientPolicy
open scoped InnerProductSpace
noncomputable section
namespace BanditRL.OnlineAdaGrad

def boxResponse {ι : Type*} [Fintype ι] (a b : ι → ℝ) (x₁ : EuclideanSpace ℝ ι)
    (loss : ℕ → EuclideanSpace ℝ ι → EReal) (p : SupportPolicy (E := EuclideanSpace ℝ ι)) (t : ℕ) : EuclideanSpace ℝ ι :=
  p t (fun j => loss j.val)
    (fun v => boxPath a b x₁
      (fun j => if _h : j < t then boxResponse a b x₁ loss p j else 0) v.val) (loss t)
termination_by t

theorem box_response_step {ι : Type*} [Fintype ι] (a b : ι → ℝ) (x₁ : EuclideanSpace ℝ ι)
    (loss : ℕ → EuclideanSpace ℝ ι → EReal) (p : SupportPolicy (E := EuclideanSpace ℝ ι)) (t : ℕ) :
    boxResponse a b x₁ loss p t =
      p t (fun j => loss j.val)
        (fun v => boxPath a b x₁ (boxResponse a b x₁ loss p) v.val) (loss t) := by
  conv_lhs => rw [boxResponse]
  congr 1
  funext v
  apply box_path_prefix
  intro j hj
  rw [dif_pos (show j < t from lt_of_lt_of_le hj (Nat.le_of_lt_succ v.isLt))]

theorem box_policy_prefix {ι : Type*} [Fintype ι] (a b : ι → ℝ) (x₁ : EuclideanSpace ℝ ι)
    (loss loss' : ℕ → EuclideanSpace ℝ ι → EReal) (p : SupportPolicy (E := EuclideanSpace ℝ ι))
    (t : ℕ) (hp : ∀ j < t, loss j = loss' j) :
    boxPath a b x₁ (boxResponse a b x₁ loss p) t =
      boxPath a b x₁ (boxResponse a b x₁ loss' p) t := by
  apply box_path_prefix
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rw [box_response_step,box_response_step a b x₁ loss',hp j hj]
    congr 1
    · funext v
      exact hp _ (v.isLt.trans hj)
    · funext v
      apply box_path_prefix
      intro m hm
      have h := lt_of_lt_of_le hm (Nat.le_of_lt_succ v.isLt)
      exact ih m h (h.trans hj)

theorem canonical_box_legal {ι : Type*} [Fintype ι] (a b : ι → ℝ) (x₁ : EuclideanSpace ℝ ι)
    (hx : ∀ i, x₁ i ∈ Icc (a i) (b i)) (loss : ℕ → EuclideanSpace ℝ ι → EReal) (T : ℕ)
    (hsub : ∀ t < T, SourceProper (loss t) ∧
      ∀ z : EuclideanSpace ℝ ι, (∀ i, z i ∈ Icc (a i) (b i)) → (SourceSubdifferential (loss t) z).Nonempty) :
    let g := boxResponse a b x₁ loss canonicalPolicy
    ∀ t < T, g t ∈ SourceSubdifferential (loss t) (boxPath a b x₁ g t) := by
  intro g t ht
  have him := (hsub t ht).2 (boxPath a b x₁ g t) (box_path_feasible a b x₁ g hx t)
  change boxResponse a b x₁ loss canonicalPolicy t ∈ _
  rw [box_response_step]
  change OnlineSubgradientDescent.currentSubgradient (loss t) (boxPath a b x₁ g t) ∈ _
  rw [OnlineSubgradientDescent.currentSubgradient,dif_pos him]
  exact Classical.choose_spec him

end BanditRL.OnlineAdaGrad

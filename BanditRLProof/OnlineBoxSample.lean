import BanditRLProof.OnlineBoxRegret
import BanditRLProof.OnlineBoxResponse
import BanditRLProof.OnlineTrainingSample
import BanditRLProof.OnlineToBatch
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Sections 3.1 and 4.2.4, pp. 24, 46–48.
Obtain a closed convex box. Construct actual pre-update decisions on a sample stream, establish strict-prefix dependence and show feasibility including the average.
-/

open MeasureTheory ProbabilityTheory Finset Set Filter
open BanditRL.OnlineConvex BanditRL.OnlineSubgradientPolicy BanditRL.OnlineTraining
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace BanditRL.OnlineAdaGrad

def boxSample {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (x₁ : EuclideanSpace ℝ ι) {N : ℕ} [NeZero N] (f : EuclideanSpace ℝ ι → Fin N → ℝ)
    {T : ℕ} (ω : Fin T → Fin N) : ℕ → EuclideanSpace ℝ ι :=
  boxPath a b x₁ (boxResponse a b x₁ (tapeLoss f (fun _ => 1) ω) canonicalPolicy)

theorem box_as_domain {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (x₁ : EuclideanSpace ℝ ι) (hx : ∀ i, x₁ i ∈ Icc (a i) (b i)) :
    ∃ V : BanditRL.OnlineGradientDescent.Domain (EuclideanSpace ℝ ι),
      ∀ z : EuclideanSpace ℝ ι, z ∈ V.carrier ↔ ∀ i, z i ∈ Icc (a i) (b i) := by
  let W : Set (EuclideanSpace ℝ ι) := {z | ∀ i, z i ∈ Icc (a i) (b i)}
  have hclosed : IsClosed W := by
    rw [show W = ⋂ i, {z : EuclideanSpace ℝ ι | z i ∈ Icc (a i) (b i)} by
          ext z
          simp [W]]
    apply isClosed_iInter
    intro i
    exact isClosed_Icc.preimage (show Continuous (fun z : EuclideanSpace ℝ ι => z i) by fun_prop)
  have hc : Convex ℝ W := by
    intro y hy z hz r s hr hs hrs i
    exact convex_Icc (a i) (b i) (hy i) (hz i) hr hs hrs
  exact ⟨⟨W,⟨x₁,hx⟩,hclosed,hc⟩,fun _ => Iff.rfl⟩

theorem sample_box_prefix {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (x₁ : EuclideanSpace ℝ ι) {N : ℕ} [NeZero N] (f : EuclideanSpace ℝ ι → Fin N → ℝ)
    {T : ℕ} (t : ℕ) (ht : t ≤ T) (ω ω' : Fin T → Fin N)
    (he : ∀ j : Fin T, j.val < t → ω j = ω' j) :
    boxSample a b x₁ f ω t = boxSample a b x₁ f ω' t := by
  apply box_policy_prefix
  intro j hj
  have hjT := hj.trans_le ht
  funext x
  simp only [tapeLoss,dif_pos hjT,he ⟨j,hjT⟩ hj]

theorem sample_box_feasible {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (x₁ : EuclideanSpace ℝ ι) (hx : ∀ i, x₁ i ∈ Icc (a i) (b i))
    {N : ℕ} [NeZero N] (f : EuclideanSpace ℝ ι → Fin N → ℝ)
    {T : ℕ} (ω : Fin T → Fin N) (s : ℕ) (i : ι) :
    boxSample a b x₁ f ω s i ∈ Icc (a i) (b i) := by
  exact box_path_feasible a b x₁ _ hx s i

theorem sample_box_average {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (x₁ : EuclideanSpace ℝ ι) (hx : ∀ i, x₁ i ∈ Icc (a i) (b i))
    {N : ℕ} [NeZero N] (f : EuclideanSpace ℝ ι → Fin N → ℝ)
    {T : ℕ} (ht : 0 < T) (ω : Fin T → Fin N) (i : ι) :
    ((range T).centerMass (fun _ => (1 : ℝ)) (boxSample a b x₁ f ω)) i ∈ Icc (a i) (b i) := by
  obtain ⟨V,hV⟩ := box_as_domain a b x₁ hx
  have hpos : 0 < ∑ _t ∈ range T, (1 : ℝ) := by simpa using (Nat.cast_pos.mpr ht : (0 : ℝ) < T)
  apply (hV _).mp _ i
  exact V.convex.centerMass_mem (fun _ _ => zero_le_one) hpos
    (fun s _ => (hV _).mpr (sample_box_feasible a b x₁ hx f ω s))

end BanditRL.OnlineAdaGrad

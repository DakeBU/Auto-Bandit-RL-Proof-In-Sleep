import BanditRLProof.OnlineSmoothRelative
/-!
Orabona v10, Definition 4.22 and Theorem 7.21 on printed pages 42 and 116.
An auxiliary sufficient condition for squared norms derived here. Lemma 4.24 states the forward remainder bound.
-/

open Finset
open Set
noncomputable section
namespace BanditRL.OnlineLearning.GroupNorm

/-- A global quadratic upper estimate with a chosen continuous linear functional at each point. -/
def upperModel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : E → ℝ) (s : ℝ) (G : E → E →L[ℝ] ℝ) : Prop :=
  ∀ x h, (p (x+h))^2 ≤ (p x)^2 + G x h + s/2 * (p h)^2

theorem vanishing_step {b c : ℝ} (hc : 0 ≤ c) (h : ∀ t : ℝ, 0 < t → b ≤ c*t) :
    b ≤ 0 := by
  by_contra! hpos
  let t := b/(c+1)
  have ht : 0 < t := by unfold t; positivity
  have he : t*(c+1) = b := div_mul_cancel₀ _ (by positivity)
  linarith [h t ht]

theorem model_lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E → ℝ} {s : ℝ} {G : E → E →L[ℝ] ℝ}
    (hp : normLaw p) (hs : 0 ≤ s) (hm : upperModel p s G) (x h : E) :
    (p x)^2 + G x h ≤ (p (x+h))^2 := by
  apply sub_nonpos.mp
  apply vanishing_step (c := s/2 * (p h)^2) (by positivity)
  intro t ht
  let z := x + (-t) • h
  have tri := hp.2.2.2 z (t • (x+h))
  have he : z + t • (x+h) = (1+t) • x := by
    rw [add_smul,one_smul,smul_add]
    simp only [z,neg_smul]
    abel
  rw [he,hp.2.2.1,hp.2.2.1,abs_of_pos ht,abs_of_pos (by positivity : 0 < 1+t)] at tri
  have hu := hm x ((-t) • h)
  rw [map_smul,smul_eq_mul,hp.2.2.1,mul_pow,sq_abs,neg_sq] at hu
  change (p z)^2 ≤ _ at hu
  apply le_of_mul_le_mul_left _ ht
  nlinarith only [hu, sq_nonneg (p z - p x),
    mul_le_mul_of_nonneg_left tri (hp.1 x),
    mul_nonneg ht.le (sq_nonneg (p (x+h)-p x))]

theorem norm_comparison {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F]
    {p : F → ℝ} (hp : normLaw p) (L : E →ₗ[ℝ] F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h, p (L h) ≤ C * ‖h‖ := by
  letI : Norm F := ⟨p⟩
  let c : NormedSpace.Core ℝ F := ⟨⟨hp.1,hp.2.2.1,hp.2.2.2⟩,hp.2.1⟩
  letI := NormedAddCommGroup.ofCore c
  letI := NormedSpace.ofCore c
  let A : E →L[ℝ] F := ⟨L,L.continuous_of_finiteDimensional⟩
  exact ⟨‖A‖,norm_nonneg _,A.le_opNorm⟩

theorem model_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p : E → ℝ} {s : ℝ} {G : E → E →L[ℝ] ℝ}
    (hp : normLaw p) (hs : 0 ≤ s) (hm : upperModel p s G) (x : E) :
    HasFDerivAt (fun z => (p z)^2) (G x) x := by
  obtain ⟨C,hC,hu⟩ := norm_comparison hp (LinearMap.id : E →ₗ[ℝ] E)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  have hc : Continuous (fun h : E => s/2 * C^2 * ‖h‖) :=
    continuous_const.mul continuous_norm
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
    (by simpa using hε : s/2 * C^2 * ‖(0:E)‖ < ε))] with h hh
  have hl : 0 ≤ (p (x+h))^2 - (p x)^2 - G x h := by linarith [model_lower hp hs hm x h]
  rw [Real.norm_eq_abs,abs_of_nonneg hl]
  calc
    _ ≤ s/2 * (p h)^2 := by linarith [hm x h]
    _ ≤ s/2 * (C * ‖h‖)^2 :=
      mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [hp.1 h,show 0 ≤ C * ‖h‖ by positivity])
        (hu h)) (by positivity)
    _ = s/2 * C^2 * ‖h‖ * ‖h‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_of_lt hh) (norm_nonneg h)

theorem model_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : E → ℝ} {s : ℝ} {G : E → E →L[ℝ] ℝ}
    (hp : normLaw p) (hs : 0 ≤ s) (hm : upperModel p s G) (x y u : E) (hu : p u ≤ 1) :
    G x u - G y u ≤ s * p (x-y) := by
  by_cases he : x = y
  · rw [he,sub_self]
    exact mul_nonneg hs (hp.1 _)
  let t := p (x-y)
  have ht : 0 < t := lt_of_le_of_ne (hp.1 _) (Ne.symm (mt (hp.2.1 _).mp (sub_ne_zero.mpr he)))
  have hd : p (y-x) = t := by
    simpa [t] using hp.2.2.1 (-1) (x-y)
  have hl := model_lower hp hs hm x ((y-x) + t • u)
  rw [← add_assoc,add_sub_cancel,map_add,map_smul,smul_eq_mul] at hl
  have h₁ := hm x (y-x)
  rw [add_sub_cancel,hd] at h₁
  have h₂ := hm y (t • u)
  rw [map_smul,smul_eq_mul,hp.2.2.1,abs_of_pos ht,mul_pow] at h₂
  have h3 : s/2 * t^2 * (p u)^2 ≤ s/2 * t^2 :=
    mul_le_of_le_one_right (by positivity) (by nlinarith [hp.1 u])
  change _ ≤ s * t
  apply le_of_mul_le_mul_left _ ht
  linarith

theorem model_smooth :
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {p : E → ℝ} {s : ℝ} {G : E → E →L[ℝ] ℝ}, normLaw p → 0 ≤ s → upperModel p s G →
    (∀ x, HasFDerivAt (fun z => (p z)^2) (G x) x) ∧
      smoothRelative p (fun z => (p z)^2) Set.univ s := by
  intro E _ _ _ p s G hp hs hm
  have hd := model_derivative hp hs hm
  refine ⟨hd,hs,⟨univ,isOpen_univ,Subset.rfl,
    fun x _ => (hd x).differentiableAt.differentiableWithinAt⟩,?_⟩
  intro x _ y _
  rw [(hd x).fderiv,(hd y).fderiv]
  apply csSup_le
  · exact ⟨_,0,((hp.2.1 _).mpr rfl).le.trans zero_le_one,rfl⟩
  rintro _ ⟨u,hu,rfl⟩
  exact model_lipschitz hp hs hm x y u hu

end BanditRL.OnlineLearning.GroupNorm

import BanditRLProof.OnlinePowerCurvature
import BanditRLProof.OnlineGroupedSmooth
/-!
Orabona v10, Corollary 7.22 on printed page 116, using Definition 4.22.
Single full square with modulus twice the exponent minus two. The grouped half square has modulus q plus s minus two.
-/

open Finset
open Set
noncomputable section
namespace BanditRL.OnlineLearning.GroupNorm

/-- Half of the squared grouped power norm. The first exponent acts inside columns. -/
def halfGroupPower {I J : Type*} [Fintype I] [Fintype J] (q s : ℝ) (X : I → J → ℝ) : ℝ :=
  (grouped (powerSize q) (powerSize s) X)^2 / 2

theorem slope_growth {g : ℝ → ℝ} {K : ℝ}
    (hd : ∀ t, ∃ B, HasDerivAt g B t ∧ B ≤ K) (t : ℝ) (ht : 0 ≤ t) :
    g t - g 0 ≤ K*t := by
  let F := fun u => K*u - g u
  choose B hb hle using hd
  have h (u : ℝ) : HasDerivAt F (K*1 - B u) u :=
    ((hasDerivAt_id' u).const_mul K).sub (hb u)
  have hm : Monotone F := by
    apply monotone_of_deriv_nonneg (fun u => (h u).differentiableAt)
    intro u
    rw [(h u).deriv,mul_one]
    exact sub_nonneg.mpr (hle u)
  have hl := hm ht
  simp only [F,mul_zero] at hl
  linarith

theorem power_upper {I : Type*} [Fintype I] {p : ℝ} (hp : 2 ≤ p) (x h : I → ℝ) :
    (powerSize p (x+h))^2 ≤ (powerSize p x)^2 + squareSlope p x h +
      (2*(p-1))/2 * (powerSize p h)^2 := by
  let F (s : ℝ) := (powerSize p (x + s • h))^2 - s * squareSlope p x h
  let D (s : ℝ) := squareSlope p (x + s • h) h - squareSlope p x h
  have hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt F (D t) t := by
    intro t _
    simpa only [one_mul] using (line_curvature hp x h t).1.sub
      ((hasDerivAt_id' t).mul_const (squareSlope p x h))
  have hu := segment_compare (c := 2 * (p-1) * (powerSize p h)^2) hd (by
    intro t ht
    simpa [D] using slope_growth (g := fun s : ℝ => squareSlope p (x + s • h) h)
      (fun s => (line_curvature hp x h s).2) t ht.1)
  simp only [F,zero_smul,one_smul,zero_mul,one_mul,add_zero,sub_zero] at hu
  linarith

theorem power_functional {I : Type*} [Fintype I] (p : ℝ) (x : I → ℝ) :
    ∃ L : (I → ℝ) →L[ℝ] ℝ, ∀ h, L h = squareSlope p x h := by
  let L : (I → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun h => squareSlope p x h
      map_add' := by
        intro h k
        simp only [squareSlope,powerSlope,Pi.add_apply,mul_add,sum_add_distrib]
      map_smul' := by
        intro t h
        simp only [RingHom.id_apply,squareSlope,powerSlope,Pi.smul_apply,smul_eq_mul]
        rw [mul_left_comm t]
        congr 1
        rw [Finset.mul_sum]
        apply sum_congr rfl
        intro i _
        ring }
  exact ⟨⟨L,L.continuous_of_finiteDimensional⟩,fun _ => rfl⟩

theorem single_power_smooth :
  ∀ {I : Type*} [Fintype I] {p : ℝ}, 2 ≤ p →
    squareSmooth (powerSize (I := I) p) (2 * (p-1)) := by
  intro I _ p hp
  choose G hG using power_functional (I := I) p
  have hm : upperModel (powerSize p) (2 * (p-1)) G := by
    intro x h
    rw [hG]
    exact power_upper hp x h
  exact (model_smooth (power_norm (by linarith : 1 ≤ p)).1 (by linarith) hm).2

theorem half_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {p f : E → ℝ} {s : ℝ} (hp : normLaw p)
    (hf : smoothRelative p f univ s) :
    smoothRelative p (fun x => f x / 2) univ (s/2) := by
  obtain ⟨W,hw,hsub,hd⟩ := hf.2.1
  have hh (x : E) : HasFDerivAt (fun y => f y / 2) ((1/2:ℝ) • fderiv ℝ f x) x := by
    have hx := hd.differentiableAt (hw.mem_nhds (hsub (mem_univ x)))
    simpa only [div_eq_inv_mul,mul_one] using hx.hasFDerivAt.const_mul (1/2:ℝ)
  refine ⟨div_nonneg hf.1 (by norm_num),⟨univ,isOpen_univ,Subset.rfl,
    fun x _ => (hh x).differentiableAt.differentiableWithinAt⟩,?_⟩
  intro x hx y hy
  rw [(hh x).fderiv,(hh y).fderiv]
  apply csSup_le
  · exact ⟨_,0,((hp.2.1 _).mpr rfl).le.trans zero_le_one,rfl⟩
  rintro _ ⟨u,hu,rfl⟩
  have ht := (abs_le.mp (directional_change hp hf hy hx u)).2.trans
    (mul_le_of_le_one_left (mul_nonneg hf.1 (hp.1 _)) hu)
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
  linarith

theorem group_power_smooth :
  ∀ {I J : Type*} [Fintype I] [Fintype J] {q s : ℝ}, 2 ≤ q → 2 ≤ s →
    smoothRelative (grouped (powerSize (I := J) q) (powerSize (I := I) s))
      (halfGroupPower q s) Set.univ (q+s-2) := by
  intro I J _ _ q s hq hs
  have hn := (power_norm (I := J) (show 1 ≤ q by linarith)).1
  obtain ⟨hm,ha⟩ := power_norm (I := I) (show 1 ≤ s by linarith)
  have h := grouped_smooth hn hm ha (power_orthant hs)
    (single_power_smooth hq) (single_power_smooth hs)
  have hh := half_smooth (grouped_norm hn hm ha) h
  rw [show (2*(q-1)+2*(s-1))/2 = q+s-2 by ring] at hh
  exact hh

end BanditRL.OnlineLearning.GroupNorm

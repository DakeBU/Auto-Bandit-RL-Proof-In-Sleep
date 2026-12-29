import BanditRLProof.OnlineEntropicLeader
/-!
Orabona v10, Algorithm 7.3, printed pp. 112–114. Use a flat score at zero for optimality.
Center the entropy by log dimension before comparing different scales.
-/

open Set Finset BanditRL.OnlineGamma BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRL.OnlineEntropy.KLBoundary

/-- Uniform at zero and the shared softmax law at positive scales. -/
def mixPoint {d : ℕ} (a : ℝ) (θ : Fin d → ℝ) (j : Fin d) : ℝ :=
  if a = 0 then 1 / (d:ℝ) else softmaxProbability (fun i => θ i / a) j

/-- Maximum regularized score, using the largest coordinate at zero. -/
def mixValue {d : ℕ} [NeZero d] (a : ℝ) (θ : Fin d → ℝ) : ℝ :=
  if a = 0 then univ.sup' univ_nonempty θ
  else a * Real.log (softmaxDenominator (fun i => θ i / a))

/-- One-step AdaHedge charge with both scores evaluated at the old scale. -/
def mixCharge {d : ℕ} [NeZero d] (a : ℝ) (θ g : Fin d → ℝ) : ℝ :=
  (if a = 0 then -univ.sup' univ_nonempty θ + univ.sup' univ_nonempty (θ-g)
   else a * Real.log (∑ j, mixPoint a θ j * Real.exp (-(g j)/a))) +
  ∑ j, g j * mixPoint a θ j

theorem mix_mass {d : ℕ} [NeZero d] (a : ℝ) (θ : Fin d → ℝ) :
    mixPoint a θ ∈ nonnegativeMassSimplex d 1 ∧ ∀ i, 0 < mixPoint a θ i := by
  by_cases h : a = 0
  · have hd : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
    have hp : ∀ i, 0 < mixPoint a θ i := by
      intro i
      simp only [mixPoint, h, if_true]
      positivity
    refine ⟨⟨fun i => (hp i).le, ?_⟩, hp⟩
    simp [mixPoint,h,hd]
  · have e : mixPoint a θ = softmaxProbability (fun i => θ i / a) := by
      funext i
      simp only [mixPoint, if_neg h]
    rw [e]
    exact ⟨softmax_mass _, softmaxProbability_pos _⟩

theorem zero_linear {d : ℕ} [NeZero d] (θ x : Fin d → ℝ)
    (hx : x ∈ nonnegativeMassSimplex d 1) :
    (∑ i, θ i * x i) ≤ mixValue 0 θ ∧
    ((∀ i, 0 < x i) → ((∑ i, θ i * x i) = mixValue 0 θ ↔ ∀ i j, θ i = θ j)) := by
  have hu (i : Fin d) : θ i ≤ mixValue 0 θ := by
    simp only [mixValue, if_true]
    exact Finset.le_sup' θ (mem_univ i)
  have he : (∑ i, (mixValue 0 θ - θ i) * x i) =
      mixValue 0 θ - ∑ i, θ i * x i := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, hx.2, mul_one]
  have hn (i : Fin d) : 0 ≤ (mixValue 0 θ - θ i) * x i :=
    mul_nonneg (sub_nonneg.mpr (hu i)) (hx.1 i)
  constructor
  · exact sub_nonneg.mp (he ▸ (sum_nonneg fun i _ => hn i) :
      0 ≤ mixValue 0 θ - ∑ i, θ i * x i)
  intro hp
  constructor
  · intro h
    have heq (i : Fin d) : mixValue 0 θ = θ i := by
      have hz := (sum_eq_zero_iff_of_nonneg (fun j _ => hn j)).mp
        (he.trans (sub_eq_zero.mpr h.symm)) i (mem_univ i)
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (hp i).ne')
    exact fun i j => (heq i).symm.trans (heq j)
  · intro hf
    obtain ⟨k,_,hk⟩ := exists_mem_eq_sup' univ_nonempty θ
    calc
      _ = ∑ i, θ k * x i := Finset.sum_congr rfl fun i _ => by rw [hf i k]
      _ = mixValue 0 θ := by rw [← mul_sum,hx.2,mul_one]; simpa [mixValue] using hk.symm

theorem zero_maximum {d : ℕ} [NeZero d] (θ : Fin d → ℝ) :
    IsGreatest ((fun x => ∑ i, θ i * x i) '' nonnegativeMassSimplex d 1) (mixValue 0 θ) := by
  obtain ⟨k,_,hk⟩ := exists_mem_eq_sup' univ_nonempty θ
  constructor
  · refine ⟨fun i => if k = i then 1 else 0, ⟨?_, by simp⟩, ?_⟩
    · intro i
      dsimp only
      split <;> norm_num
    · simpa [mixValue] using hk.symm
  · rintro _ ⟨x,hx,rfl⟩
    exact (zero_linear θ x hx).1

theorem positive_gap {d : ℕ} [NeZero d] (a : ℝ) (θ x : Fin d → ℝ) (ha : 0 < a)
    (hx : x ∈ nonnegativeMassSimplex d 1) :
    mixValue a θ - ((∑ j, θ j * x j) - a * entropy x) = a * finiteKL x (mixPoint a θ) := by
  have e : mixPoint a θ = softmaxProbability (fun i => θ i / a) := by
    funext i
    simp only [mixPoint, if_neg ha.ne']
  rw [e, ← log_gap _ x hx, mixValue,if_neg ha.ne',mul_sub,mul_sub,Finset.mul_sum]
  have h (j : Fin d) : a * (θ j / a * x j) = θ j * x j := by field_simp
  simp only [h]

theorem mix_maximum :
  ∀ {d : ℕ} [NeZero d] (a : ℝ) (θ : Fin d → ℝ), 0 ≤ a →
    let V := nonnegativeMassSimplex d 1
    let F := fun x => (∑ j, θ j * x j) - a * entropy x
    IsGreatest (F '' V) (mixValue a θ) ∧
      mixPoint a θ ∈ V ∧ (∀ j, 0 < mixPoint a θ j) ∧
      (F (mixPoint a θ) = mixValue a θ ↔ (a = 0 → ∀ j k, θ j = θ k)) := by
  intro d _ a θ ha V F
  have hp := mix_mass a θ
  refine ⟨?_,hp.1,hp.2,?_⟩
  · rcases ha.eq_or_lt with h|h
    · subst a
      simpa [V,F] using zero_maximum θ
    · have hv (x : Fin d → ℝ) (hx : x ∈ V) :
          F x ≤ mixValue a θ ∧ (F x = mixValue a θ ↔ x = mixPoint a θ) := by
        have he : mixValue a θ - F x = a * finiteKL x (mixPoint a θ) := positive_gap a θ x h hx
        have hk := closed_comparator x _ hx hp.2 hp.1.2
        have hn : 0 ≤ finiteKL x (mixPoint a θ) :=
          le_trans (by positivity) hk.1
        refine ⟨sub_nonneg.mp (he.symm ▸ mul_nonneg h.le hn), ?_⟩
        rw [eq_comm,← sub_eq_zero,he,mul_eq_zero,or_iff_right h.ne',hk.2]
      refine ⟨⟨mixPoint a θ,hp.1,(hv _ hp.1).2.mpr rfl⟩,?_⟩
      rintro _ ⟨x,hx,rfl⟩
      exact (hv x hx).1
  · rcases ha.eq_or_lt with h|h
    · subst a
      simpa [F] using (zero_linear θ _ hp.1).2 hp.2
    · have hk := (closed_comparator _ _ hp.1 hp.2 hp.1.2).2.mpr rfl
      have he := positive_gap a θ _ h hp.1
      rw [hk,mul_zero] at he
      exact iff_of_true (sub_eq_zero.mp he).symm (fun e => (h.ne' e).elim)

theorem mix_ratio {d : ℕ} [NeZero d] (a : ℝ) (θ g : Fin d → ℝ) (ha : 0 < a) :
    (∑ j, mixPoint a θ j * Real.exp (-(g j)/a)) =
      softmaxDenominator (fun i => (θ-g) i / a) /
        softmaxDenominator (fun i => θ i / a) := by
  unfold softmaxDenominator
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  simp only [mixPoint,if_neg ha.ne',softmaxProbability,softmaxDenominator,
    div_mul_eq_mul_div,← Real.exp_add,Pi.sub_apply,← add_div, sub_eq_add_neg]

theorem mix_difference :
  ∀ {d : ℕ} [NeZero d] (a : ℝ) (θ g : Fin d → ℝ), 0 ≤ a →
    mixCharge a θ g =
      mixValue a (θ-g) - mixValue a θ + ∑ j, g j * mixPoint a θ j := by
  intro d _ a θ g ha
  rcases ha.eq_or_lt with h|h
  · subst a
    simp only [mixCharge,mixValue,if_true]
    ring
  · simp only [mixCharge,mixValue,if_neg h.ne',mix_ratio a θ g h,
      Real.log_div (softmaxDenominator_pos _).ne' (softmaxDenominator_pos _).ne',mul_sub]

theorem centered_decrease :
  ∀ {d : ℕ} [NeZero d] (a b : ℝ) (θ : Fin d → ℝ), 0 ≤ a → a ≤ b →
    mixValue b θ - b * Real.log d ≤ mixValue a θ - a * Real.log d := by
  intro d _ a b θ ha hab
  obtain ⟨x,hx,he⟩ := (mix_maximum b θ (ha.trans hab)).1.1
  have hu := (mix_maximum a θ ha).1.2 ⟨x,hx,rfl⟩
  have hn := (entropy_range x hx).1
  dsimp only at he hu
  nlinarith only [he,hu,mul_nonneg (sub_nonneg.mpr hab) hn]

theorem mean_bounds {d : ℕ} (g x : Fin d → ℝ) (hx : x ∈ nonnegativeMassSimplex d 1) :
    -‖g‖ ≤ (∑ j, g j * x j) ∧ (∑ j, g j * x j) ≤ ‖g‖ := by
  have h (j : Fin d) : -‖g‖ ≤ g j ∧ g j ≤ ‖g‖ :=
    abs_le.mp (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm g j)
  constructor
  · calc
      _ = ∑ j, -‖g‖ * x j := by rw [← mul_sum,hx.2,mul_one]
      _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h j).1 (hx.1 j)
  · calc
      _ ≤ ∑ j, ‖g‖ * x j := sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (h j).2 (hx.1 j)
      _ = _ := by rw [← mul_sum,hx.2,mul_one]

theorem zero_charge {d : ℕ} [NeZero d] (θ g : Fin d → ℝ)
    (hθ : ∀ i j, θ i = θ j) :
    mixCharge 0 θ g = 0 ↔ ∀ i j, g i = g j := by
  let x := mixPoint 0 θ
  have hp := mix_mass 0 θ
  have e := (zero_linear θ x hp.1).2 hp.2 |>.mpr hθ
  have e' := (zero_linear (θ-g) x hp.1).2 hp.2
  rw [mix_difference _ _ _ le_rfl]
  change mixValue 0 (θ-g) - mixValue 0 θ + (∑ i, g i * x i) = 0 ↔ _
  have hf : (∀ i j, (θ-g) i = (θ-g) j) ↔ ∀ i j, g i = g j := by
    simp only [Pi.sub_apply]
    constructor <;> intro h i j <;> linarith only [h i j,hθ i j]
  rw [← hf, ← e']
  simp only [Pi.sub_apply, sub_mul, sum_sub_distrib]
  constructor <;> intro h <;> linarith only [h,e]

theorem charge_bounds :
  ∀ {d : ℕ} [NeZero d] (a : ℝ) (θ g : Fin d → ℝ), 0 ≤ a →
    (a = 0 → ∀ j k, θ j = θ k) →
    0 ≤ mixCharge a θ g ∧ mixCharge a θ g ≤ 2 * ‖g‖ ∧
      (0 < a → mixCharge a θ g ≤ ‖g‖^2 / (2*a)) ∧
      (a = 0 → (mixCharge a θ g = 0 ↔ ∀ j k, g j = g k)) := by
  intro d _ a θ g ha ht
  let x := mixPoint a θ
  have hx : x ∈ nonnegativeMassSimplex d 1 := (mix_mass a θ).1
  have hu := (mix_maximum a θ ha).2.2.2.mpr ht
  have hl := (mix_maximum a (θ-g) ha).1.2 ⟨x,hx,rfl⟩
  obtain ⟨y,hy,he⟩ := (mix_maximum a (θ-g) ha).1.1
  have hb := (mix_maximum a θ ha).1.2 ⟨y,hy,rfl⟩
  have heq : mixCharge a θ g = mixValue a (θ-g) - mixValue a θ + ∑ i, g i * x i :=
    mix_difference _ _ _ ha
  change (∑ j, θ j * x j) - a * entropy x = mixValue a θ at hu
  simp only [Pi.sub_apply,sub_mul,sum_sub_distrib] at hl he
  refine ⟨by linarith only [heq,hu,hl],?_,?_,?_⟩
  · linarith only [heq,he,hb,(mean_bounds g y hy).1,(mean_bounds g x hx).2]
  · intro h
    have hk := positive_gap a θ y h hy
    have hc := entropy_cost y x g hy (mix_mass a θ).2 hx.2 a h
    simp only [mul_sub,sum_sub_distrib] at hc
    change mixValue a θ - ((∑ j, θ j * y j) - a * entropy y) = a * finiteKL y x at hk
    linarith only [heq,he,hk,hc]
  · intro h
    subst a
    exact zero_charge θ g (ht rfl)

end BanditRL.OnlineEntropy.KLBoundary

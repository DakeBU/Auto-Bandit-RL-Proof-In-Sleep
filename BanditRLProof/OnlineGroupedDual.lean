import BanditRLProof.OnlineGroupedNorm
/-!
Orabona v10, Definition 4.15 and Lemma 7.20, printed pp. 41 and 115.
Use signed linear functionals on each finite-dimensional column. The group identity is attributed to Kakade et al. (2009), Lemma 17.
-/

open Finset
noncomputable section
namespace BanditRL.OnlineLearning.GroupNorm

/-- Supremum of a real function over the closed unit ball of the supplied size. -/
def supportValue {E : Type*} (p f : E → ℝ) : ℝ :=
  sSup (f '' {x | p x ≤ 1})

theorem support_attained :
  ∀ {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {p : E → ℝ}, normLaw p → ∀ f : E →ₗ[ℝ] ℝ,
      (∃ x, p x ≤ 1 ∧ f x = supportValue p f) ∧
      ∀ x, f x ≤ p x * supportValue p f := by
  intro E _ _ _ p hp f
  letI : Norm E := ⟨p⟩
  let c : NormedSpace.Core ℝ E := ⟨⟨hp.1,hp.2.2.1,hp.2.2.2⟩,hp.2.1⟩
  letI := NormedAddCommGroup.ofCore c
  letI := NormedSpace.ofCore c
  have hK : IsCompact {x | p x ≤ 1} := by
    have he : {x | p x ≤ 1} = Metric.closedBall (0:E) 1 := by
      ext x
      rw [Set.mem_setOf_eq,Metric.mem_closedBall,dist_zero_right]
      rfl
    rw [he]
    exact isCompact_closedBall _ _
  have hn : Set.Nonempty {x | p x ≤ 1} := ⟨0,le_trans ((hp.2.1 0).mpr rfl).le zero_le_one⟩
  obtain ⟨x,hx,hm⟩ := hK.exists_isMaxOn hn f.continuous_of_finiteDimensional.continuousOn
  have he : f x = supportValue p f := by
    symm
    exact IsGreatest.csSup_eq ⟨⟨x,hx,rfl⟩,by
      rintro _ ⟨z,hz,rfl⟩
      exact hm hz⟩
  refine ⟨⟨x,hx,he⟩,?_⟩
  intro z
  by_cases hz : p z = 0
  · rw [(hp.2.1 z).mp hz, map_zero, (hp.2.1 0).mpr rfl,zero_mul]
  have hpz := lt_of_le_of_ne (hp.1 z) (Ne.symm hz)
  have h₁ : p ((p z)⁻¹ • z) ≤ 1 := by
    rw [hp.2.2.1,abs_of_pos (inv_pos.mpr hpz),inv_mul_cancel₀ hz]
  have h₂ : f ((p z)⁻¹ • z) ≤ f x := hm h₁
  rw [map_smul,smul_eq_mul,inv_mul_le_iff₀ hpz, he] at h₂
  exact h₂

theorem grouped_dual :
  ∀ {I E : Type*} [Fintype I] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {p : E → ℝ} {q : (I → ℝ) → ℝ}, normLaw p → normLaw q → absoluteSymmetry q →
    ∀ f : I → E →ₗ[ℝ] ℝ,
      supportValue (grouped p q) (fun X => ∑ i, f i (X i)) =
        supportValue q (fun t => ∑ i, t i * supportValue p (f i)) := by
  intro I E _ _ _ _ p q hp hq hs f
  apply csSup_eq_csSup_of_forall_exists_le
  · rintro _ ⟨X,hX,rfl⟩
    exact ⟨_,⟨fun i => p (X i),hX,rfl⟩,sum_le_sum fun i _ =>
      (support_attained hp (f i)).2 (X i)⟩
  · rintro _ ⟨t,ht,rfl⟩
    choose u hu he using fun i => (support_attained hp (f i)).1
    let X := fun i => t i • u i
    have hX : grouped p q X ≤ 1 := by
      refine le_trans (coordinate_mono hq hs _ t ?_) ht
      intro i
      rw [abs_of_nonneg (hp.1 _),hp.2.2.1]
      exact mul_le_of_le_one_right (abs_nonneg _) (hu i)
    refine ⟨_,⟨X,hX,rfl⟩,le_of_eq ?_⟩
    apply sum_congr rfl
    intro i _
    rw [show X i = t i • u i from rfl,map_smul,he i,smul_eq_mul]

end BanditRL.OnlineLearning.GroupNorm

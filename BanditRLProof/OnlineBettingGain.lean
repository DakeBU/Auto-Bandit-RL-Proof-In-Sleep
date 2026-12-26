import BanditRLProof.OnlineSignedStakes
import BanditRLProof.MartingaleDifference

/-!
Francesco Orabona, arXiv 1912.13213v10, printed pp. 26–27, PDF pp. 38–39.
Reuse the martingale difference contract for the cumulative signed gains of Example 3.8. The initial value is zero.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

noncomputable section
namespace BanditRL.OnlineBetting

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

def netGain (c : ℕ → Ω → Bool) (x : (t : ℕ) → (Fin t → Bool) → ℝ)
    (t : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ range t, netStep c x i ω

theorem example_3_8 (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : ℕ → Ω → Bool) (hc : ∀ i, Measurable (c i))
    (F : Filtration ℕ mΩ)
    (hp : ∀ i, F i = MeasurableSpace.comap (past c i) inferInstance)
    (hfair : ∀ i, μ.real {ω | c i ω = true} = 1/2)
    (hind : ∀ i, Indep (MeasurableSpace.comap (c i) inferInstance) (F i) μ)
    (x : (i : ℕ) → (Fin i → Bool) → ℝ) :
    netGain c x 0 = (fun _ => 0) ∧ Martingale (netGain c x) F μ ∧
      ∀ t, μ[netGain c x (t + 1) | F t] =ᵐ[μ] netGain c x t := by
  let A : ℕ → Ω → ℝ
    | 0 => fun _ => 0
    | i+1 => netStep c x i
  have h := predictable_net_step μ c hc F hp hfair hind x
  have hy : BanditRLProof.MartingaleDiff.SuccMartingaleDifference μ F A := by
    refine ⟨?_, ?_, fun i => (h i).2.2.2⟩
    · intro i
      cases i with
      | zero => exact stronglyMeasurable_const
      | succ j => exact (h j).2.1.stronglyMeasurable
    · intro i
      cases i with
      | zero => exact integrable_const _
      | succ j => exact (h j).2.2.1
  have eq : BanditRLProof.MartingaleDiff.partialSumsSucc A = netGain c x := by
    funext t ω
    simp [BanditRLProof.MartingaleDiff.partialSumsSucc, netGain, A, Finset.sum_apply]
  have hm := BanditRLProof.MartingaleDiff.martingale_partialSumsSucc_of_succMartingaleDifference μ hy
  rw [eq] at hm
  exact ⟨by funext ω; simp [netGain], hm, fun t => hm.condExp_ae_eq (Nat.le_succ t)⟩

end BanditRL.OnlineBetting

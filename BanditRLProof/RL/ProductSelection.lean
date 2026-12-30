import BanditRLProof.RL.EpisodeHistory

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 75, 77.
Average a selected independent entry when replacing its value cannot change the selection or the test.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

theorem cell_exchange_mass {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (ν : ι → Measure V) [∀ i, IsProbabilityMeasure (ν i)]
    (i : ι) (ω : ι → V) (z : V) :
    (Measure.pi ν).real {Function.update ω i z} * (ν i).real {ω i} =
      (Measure.pi ν).real {ω} * (ν i).real {z} := by
  let m := fun (v : ι → V) j => (ν j).real {v j}
  have fact (v : ι → V) :
      (Measure.pi ν).real {v} = m v i * ∏ j ∈ univ.erase i, m v j := by
    rw [mul_prod_erase _ _ (mem_univ i)]
    simp only [m,Measure.real,Measure.pi_singleton,ENNReal.toReal_prod]
  have rest : ∏ j ∈ univ.erase i, m (Function.update ω i z) j =
      ∏ j ∈ univ.erase i, m ω j := by
    apply prod_congr rfl
    intro j hj
    simp only [m,Function.update_of_ne (mem_erase.mp hj).1]
  rw [fact,fact,rest]
  simp only [m,Function.update_self]
  ring

theorem refresh_integral {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (ν : ι → Measure V) [∀ i, IsProbabilityMeasure (ν i)]
    (i : ι) (f : (ι → V) → ℝ) :
    (∫ ω, f ω ∂Measure.pi ν) = ∫ ω, ∫ z, f (Function.update ω i z) ∂ν i ∂Measure.pi ν := by
  let τ := fun p : (ι → V) × V => (Function.update p.1 i p.2,p.1 i)
  have flip : Function.Involutive τ := by
    rintro ⟨ω,z⟩
    simp [τ,Function.update_idem]
  let g := fun p : (ι → V) × V =>
    ((Measure.pi ν).real {p.1} * (ν i).real {p.2}) * f p.1
  have h := Equiv.sum_comp (Function.Involutive.toPerm τ flip) g
  change (∑ p, g (τ p)) = ∑ p, g p at h
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp only [τ,g,cell_exchange_mass ν i] at h
  have aux (F : (ι → V) → V → ℝ) :
      (∫ ω, ∫ z, F ω z ∂ν i ∂Measure.pi ν) =
        ∑ ω, ∑ z, ((Measure.pi ν).real {ω} * (ν i).real {z}) * F ω z := by
    simp only [integral_fintype Integrable.of_finite,smul_eq_mul,mul_sum,mul_assoc]
  calc
    _ = ∫ ω, ∫ _z, f ω ∂ν i ∂Measure.pi ν := by
      simp only [integral_const,probReal_univ,one_smul]
    _ = _ := by rw [aux,aux]; exact h.symm

theorem branch_preserved {ι V : Type*} [DecidableEq ι]
    (J : (ι → V) → ι) (hj : ∀ ω z, J (Function.update ω (J ω) z) = J ω)
    (ω : ι → V) (i : ι) (z : V) :
    J (Function.update ω i z) = i ↔ J ω = i := by
  constructor
  · intro he
    have h := hj (Function.update ω i z) (ω i)
    rw [he,Function.update_idem,Function.update_eq_self] at h
    exact h
  · intro he
    simpa only [he] using hj ω z

theorem selected_integral {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V]
    [MeasurableSpace V] [MeasurableSingletonClass V] (ν : ι → Measure V) [∀ i, IsProbabilityMeasure (ν i)]
    (J : (ι → V) → ι) (hj : ∀ ω z, J (Function.update ω (J ω) z) = J ω)
    (f : (ι → V) → V → ℝ) (hf : ∀ ω z, f (Function.update ω (J ω) z) = f ω) :
    (∫ ω, f ω (ω (J ω)) ∂Measure.pi ν) = ∫ ω, ∫ z, f ω z ∂ν (J ω) ∂Measure.pi ν := by
  let μ := Measure.pi ν
  let L := fun i ω => if J ω = i then f ω (ω i) else 0
  let R := fun i ω => if J ω = i then ∫ z, f ω z ∂ν i else 0
  have fixed (i : ι) : (∫ ω, L i ω ∂μ) = ∫ ω, R i ω ∂μ := by
    rw [show μ = Measure.pi ν from rfl, refresh_integral ν i (L i)]
    apply integral_congr_ae
    filter_upwards with ω
    by_cases hi : J ω = i
    · have same (z : V) : f (Function.update ω i z) = f ω := by
        simpa only [hi] using hf ω z
      simp only [L,R,branch_preserved J hj,hi,if_true,same,Function.update_self]
    · simp only [L,R,branch_preserved J hj,hi,if_false,integral_zero]
  have eq : (∫ ω, ∑ i, L i ω ∂μ) = ∫ ω, ∑ i, R i ω ∂μ := by
    rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite),
      integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
    exact sum_congr rfl fun i _ => fixed i
  simpa only [L,R,sum_ite_eq,mem_univ,if_true] using eq

end BanditRLProof.RL.TabularExploration

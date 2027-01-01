import BanditRLProof.OnlineEntropyEdge
open Set Finset BanditRL.OnlineGamma
noncomputable section
open BanditRL.OnlineEntropy.KLBoundary
namespace Tests.EdgeCanary

open BanditRL.OnlineEntropy

theorem weighted_signature :
    ∀ {d : ℕ} (c : Fin d → ℝ), (∀ i, 0 < c i) →
      Convex ℝ (entropyFeasible c) ∧
      ∀ x ∈ entropyFeasible c, ∀ y ∈ entropyFeasible c, ∀ a : ℝ, 0 < a → a < 1 →
        entropyOnL1 c (a • x + (1 - a) • y) ≤
          a * entropyOnL1 c x + (1 - a) * entropyOnL1 c y -
            a * (1 - a) / 2 * ‖x - y‖ ^ 2 :=
  weightedEntropy_l1_interpolation

theorem curvature_at_one : deriv (deriv scalarGap) 1 = 0 :=
  (scalarGap_curvature 1 zero_lt_one).2.2.2.mpr rfl

theorem three_way :
    divergence (massSimplexVertex (n := 3) 1 0) (fun _ => 1/3) = Real.log 3 := by
  rw [vertex_value _ _ (by intros; norm_num) (by norm_num [Finset.sum_const])]
  simp [one_div]

theorem finite_zero_denominator :
    finiteKL (binaryVector 1) (binaryVector 0) = 0 ∧ binaryVector 1 ≠ binaryVector 0 := by
  constructor
  · norm_num [finiteKL,binaryVector,Fin.sum_univ_two]
  · intro h
    have he := congrFun h 0
    norm_num [binaryVector] at he

theorem binary_tail (M : ℝ) :
    ∃ y : Fin 2 → ℝ, (∀ i, 0 < y i) ∧ (∑ i, y i) = 1 ∧
      M < divergence (massSimplexVertex (n := 2) 1 1) y := by
  obtain ⟨y,hy,sy,_,h⟩ := arbitrary_diameter (d := 2) le_rfl 1 M
  exact ⟨y,hy,sy,h⟩

end Tests.EdgeCanary

import BanditRLProof.RL.PayingRow

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–121.
Separate the zero-step reading of the displayed upper bound in Theorem 10.3.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem better_paying_action (P : Kernel (Unit × Bool) Unit) [IsMarkovKernel P] :
    2 ≤ topV P payingReward (1/2) () := by
  let π := Kernel.deterministic (fun _ : Unit => true) (measurable_of_countable _)
  have hd := average_flow P π (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num) (Measure.dirac ())
  have h := (hd.2.2 payingReward paying_range).trans_le
    (dual_bound P paying_range (by norm_num) (by norm_num) hd.1)
  have he : stateValue P π payingReward (1/2) () ≤ topV P payingReward (1/2) () := by
    have hu : ({()} : Set Unit) = Set.univ := by ext x; exact iff_of_true (by cases x; exact Set.mem_singleton _) (Set.mem_univ _)
    simpa only [primalCost,Fintype.sum_unique, show (default : Unit) = () from rfl,hu,probReal_univ,one_mul] using h
  rw [paying_row_value] at he
  simpa [π,Kernel.deterministic_apply,measureReal_def] using he

theorem zero_step_failure (P : Kernel (Unit × Bool) Unit) [IsMarkovKernel P] :
    let μ := Measure.dirac ()
    let z := gradientTrajectory (logitReturn P μ (1/2) payingReward) 0 0
    letI := (show ∀ y : Unit → Bool → ℝ, IsMarkovKernel (softmaxTable y) from softmax_table_markov)
    (∀ s, 0 < μ.real {s}) ∧ (0:ℝ) ≤ (1-1/2)^3/8 ∧
      ¬ Tendsto (fun t => stateValue P (softmaxTable (z t)) payingReward (1/2) ()) atTop
        (𝓝 (topV P payingReward (1/2) ())) := by
  intro μ z
  letI : ∀ y : Unit → Bool → ℝ, IsMarkovKernel (softmaxTable y) := softmax_table_markov
  refine ⟨fun s => by cases s; rw [show ({()} : Set Unit) = Set.univ by ext x; cases x; simp,probReal_univ]; exact zero_lt_one, by norm_num, ?_⟩
  intro h
  have he : Tendsto (fun t => stateValue P (softmaxTable (z t)) payingReward (1/2) ())
      atTop (𝓝 1) := by
    simp only [z,zero_trajectory,uniform_paying_value]
    exact tendsto_const_nhds
  have hlim := tendsto_nhds_unique h he
  linarith [better_paying_action P]

end BanditRLProof.PolicyGradient

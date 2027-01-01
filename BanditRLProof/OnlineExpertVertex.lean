import BanditRLProof.OnlineEntropyEdge
import BanditRLProof.OnlineLearningRegret
import Mathlib.Tactic

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, p. 85.
Read the action regret as a comparison of vertices and compute one conditional average.
-/

open Finset BanditRL.OnlineGamma BanditRL.OnlineLearning

noncomputable section

namespace BanditRL.OnlineExperts

theorem expert_vertex {d : ℕ} (v : Fin d → ℝ) (j : Fin d) :
    massSimplexVertex 1 j ∈ nonnegativeMassSimplex d 1 ∧
    ∑ k, v k * massSimplexVertex 1 j k = v j := by
  refine ⟨BanditRL.OnlineEntropy.KLBoundary.vertex_mass j,?_⟩
  simp [massSimplexVertex,Pi.single_apply]

theorem expert_vertex_regret {d : ℕ} (g : ℕ → Fin d → ℝ) (a : ℕ → Fin d) (i : Fin d) (T : ℕ) :
    comparatorRegret (fun t v => ∑ k, g t k * v k)
      (fun t => massSimplexVertex 1 (a t)) (massSimplexVertex 1 i) T =
    ∑ t ∈ range T, (g t (a t) - g t i) := by
  rw [comparatorRegret,← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [(expert_vertex (g t) (a t)).2,(expert_vertex (g t) i).2]

theorem expert_average {d : ℕ} {p : Fin d → ℝ} (hp : p ∈ nonnegativeMassSimplex d 1)
    (v : Fin d → ℝ) (i : Fin d) :
    (∑ j, p j * (v j - v i)) = (∑ j, v j * p j) - v i := by
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hp.2,one_mul]
  congr 1
  exact sum_congr rfl fun j _ => mul_comm _ _

end BanditRL.OnlineExperts

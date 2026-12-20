import BanditRLProof.OnlineSleepingReduction

open Finset BanditRL.OnlineLearning BanditRL.OnlineExperts
noncomputable section
namespace Tests.SleepCanary

def levels : Fin 3 → ℝ := ![1,1/2,0]
def backup : Fin 3 → ℝ := ![1/2,1/2,0]
def weights : BaseLearner 3 := fun _ _ => ![1,2,7]
def losses (m : ℝ) : Fin 3 → ℝ := ![4,0,m]
def triple : Fin 3 → ℝ := ![0,3,0]

theorem dormant (m : ℝ) :
    let p := activePlay weights (fun _ => levels) (fun _ => backup) (fun _ => losses m)
    let y := observed weights (fun _ => levels) (fun _ => backup) (fun _ => losses m)
    p 0 = backup ∧ y 0 = ![2,-1,0] ∧
    (∑ i, triple i) = 3 ∧ sleepingRegret (fun _ => levels) (fun _ => losses m) p triple 1 = 3 ∧
    comparatorRegret (expertLoss y) (fun _ => weights 0 (fun _ => 0)) triple 1 = 3 := by
  intro p y
  have hp : p 0 = backup := by
    funext i
    fin_cases i <;> norm_num [p,activePlay,proposal,weights,awake,advice,posSum,Fin.sum_univ_succ,levels,backup]
  have hy : y 0 = ![2,-1,0] := by
    change observed _ _ _ _ _ = _
    rw [read_signal]
    change signal levels (p 0) (losses m) = _
    rw [hp]
    funext i
    have he : ![(1:ℝ)/2,1/2,0] (2 : Fin 3) = 0 := rfl
    fin_cases i <;> norm_num [signal,levels,losses,backup,Fin.sum_univ_succ,he]
  refine ⟨hp,hy,?_,?_,?_⟩
  · norm_num [triple,Fin.sum_univ_succ]
  · norm_num [sleepingRegret,expertLoss,sum_range_one,hp,triple,levels,backup,losses,Fin.sum_univ_succ,show ![(1:ℝ)/2,1/2,0] (2 : Fin 3) = 0 from rfl]
  · norm_num [comparatorRegret,expertLoss,sum_range_one,hy,triple,weights,Fin.sum_univ_succ]
    rfl

theorem corner_cases (m : ℝ) :
    awake levels backup ![0,0,7] = backup ∧
    awake ![(1:ℝ),0,0] ![1,0,0] ![0,1,2] = ![1,0,0] ∧
    signal ![(1:ℝ),0,0] ![1,0,0] (losses m) = 0 ∧
    ¬ ∃ q : Fin 3 → ℝ, activeLaw (fun _ => 0) q := by
  refine ⟨?_,?_,?_,?_⟩
  · funext i
    norm_num [awake,advice,posSum,levels,Fin.sum_univ_succ]
  · funext i
    norm_num [awake,advice,posSum,Fin.sum_univ_succ]
  · funext i
    fin_cases i <;> norm_num [signal,Fin.sum_univ_succ,losses]
  · rw [← fallback_exists (fun _ : Fin 3 => (0:ℝ)) (fun _ => le_rfl)]
    simp

#print axioms dormant
#print axioms corner_cases
end Tests.SleepCanary
end

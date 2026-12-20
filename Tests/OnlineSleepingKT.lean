import BanditRLProof.OnlineSleepingKT

open Finset BanditRL.OnlineKT BanditRL.OnlineExperts
noncomputable section
namespace Tests.AwakeCanary

def trio (x y z : ℝ) (i : Fin 3) := if i.val = 0 then x else if i.val = 1 then y else z

def mask (t : ℕ) := if t < 2 then trio 1 1 0 else if t = 2 then trio 1 0 1
  else if t = 3 then trio 1 1 1 else trio 0 0 1

def loss (t : ℕ) := if t = 0 then trio 1 0 999 else if t = 1 then trio 1 0 (-999)
  else if t = 2 then trio 0 999 1 else if t = 3 then trio 1 0 0 else trio 4 9 3

def z := rawStake (fun _ => 1) 1 mask loss
def p := awakePrediction (fun _ => 1) 1 mask loss
def f (t : ℕ) (i : Fin 3) := awakeSlopes (fun _ => 1) 1 mask loss i t

theorem raw (t : ℕ) (i : Fin 3) :
    z t i = -(∑ j ∈ range t, f j i) / (((ticks (fun j => f j i) t : ℝ)+1)*1) *
      (1 - ∑ j ∈ range t, f j i / 1 * z j i) :=
  skip_update 1 1 (fun j => f j i) t

theorem play (t : ℕ) (i : Fin 3) :
    p t i = awake (mask t) (uniformActive (mask t)) (fun j => max (z t j) 0) i := by
  have h : proposal (sleeper (fun _ => 1) 1) mask (fun j => uniformActive (mask j)) loss t =
      fun j => max (z t j) 0 := funext (stake_link (fun _ => 1) 1 mask loss t)
  rw [← h]
  rfl

theorem feedback (t : ℕ) (i : Fin 3) :
    f t i = raySlope (z t i) (signal (mask t) (p t) (loss t) i) := by
  have e := process_step 1 1 (fun j => awakeFeedback (fun _ => 1) 1 mask loss j i) t
  change f t i = raySlope (z t i) (observed _ _ _ _ t i) at e
  rw [read_signal] at e
  exact e

theorem cardinal (a : Fin 3 → ℝ) :
    ((activeSet a).card : ℝ) = (∑ i, if 0 < a i then (1:ℝ) else 0) :=
  (sum_boole (fun i => 0 < a i) univ).symm

theorem five_rounds :
    z 4 = trio (-7/32) (1/4) (-1/4) ∧ p 4 = trio 0 0 1 ∧
      f 1 = trio 0 0 0 ∧ f 3 = trio 1 0 0 ∧ ticks (fun j => f j 0) 5 = 3 := by
  have z0 : z 0 = trio 0 0 0 := by
    funext j
    rw [raw]
    fin_cases j <;> norm_num [ticks,sum_range_succ,trio]
  have p0 : p 0 = trio (1/2) (1/2) 0 := by
    funext j
    rw [play,z0]
    fin_cases j <;> norm_num [awake,advice,posSum,uniformActive,cardinal,-Finset.sum_boole,Fin.sum_univ_succ,mask,trio]
  have f0 : f 0 = trio (1/2) (-1/2) 0 := by
    funext j
    rw [feedback,z0,p0]
    fin_cases j <;> norm_num [raySlope,signal,Fin.sum_univ_succ,mask,loss,trio]
  have z1 : z 1 = trio (-1/4) (1/4) 0 := by
    funext j
    rw [raw]
    fin_cases j <;> norm_num [ticks,sum_range_succ,trio,z0,f0]
  have p1 : p 1 = trio 0 1 0 := by
    funext j
    rw [play,z1]
    fin_cases j <;> norm_num [awake,advice,posSum,uniformActive,cardinal,-Finset.sum_boole,Fin.sum_univ_succ,mask,trio]
  have f1 : f 1 = trio 0 0 0 := by
    funext j
    rw [feedback,z1,p1]
    fin_cases j <;> norm_num [raySlope,signal,Fin.sum_univ_succ,mask,loss,trio]
  have z2 : z 2 = trio (-1/4) (1/4) 0 := by
    funext j
    rw [raw]
    fin_cases j <;> norm_num [ticks,sum_range_succ,trio,z0,f0,z1,f1]
  have p2 : p 2 = trio (1/2) 0 (1/2) := by
    funext j
    rw [play,z2]
    fin_cases j <;> norm_num [awake,advice,posSum,uniformActive,cardinal,-Finset.sum_boole,Fin.sum_univ_succ,mask,trio]
  have f2 : f 2 = trio (-1/2) 0 (1/2) := by
    funext j
    rw [feedback,z2,p2]
    fin_cases j <;> norm_num [raySlope,signal,Fin.sum_univ_succ,mask,loss,trio]
  have z3 : z 3 = trio 0 (1/4) (-1/4) := by
    funext j
    rw [raw]
    fin_cases j <;> norm_num [ticks,sum_range_succ,trio,z0,f0,z1,f1,z2,f2]
  have p3 : p 3 = trio 0 1 0 := by
    funext j
    rw [play,z3]
    fin_cases j <;> norm_num [awake,advice,posSum,uniformActive,cardinal,-Finset.sum_boole,Fin.sum_univ_succ,mask,trio]
  have f3 : f 3 = trio 1 0 0 := by
    funext j
    rw [feedback,z3,p3]
    fin_cases j <;> norm_num [raySlope,signal,Fin.sum_univ_succ,mask,loss,trio]
  have z4 : z 4 = trio (-7/32) (1/4) (-1/4) := by
    funext j
    rw [raw]
    fin_cases j <;> norm_num [ticks,sum_range_succ,trio,z0,f0,z1,f1,z2,f2,z3,f3]
  have p4 : p 4 = trio 0 0 1 := by
    funext j
    rw [play,z4]
    fin_cases j <;> norm_num [awake,advice,posSum,uniformActive,cardinal,-Finset.sum_boole,Fin.sum_univ_succ,mask,trio]
  have f4 : f 4 = trio 0 0 0 := by
    funext j
    rw [feedback,z4,p4]
    fin_cases j <;> norm_num [raySlope,signal,Fin.sum_univ_succ,mask,loss,trio]
  refine ⟨z4,p4,f1,f3,?_⟩
  norm_num [ticks,sum_range_succ,f0,f1,f2,f3,f4,trio]

end Tests.AwakeCanary
end

import BanditRLProof.OnlineGroupPower
open Finset
open Set
noncomputable section
open BanditRL.OnlineLearning.GroupNorm
namespace Tests.OnlineGroupPowerCanary

theorem fractional_single {I : Type*} [Fintype I] :
    squareSmooth (powerSize (I := I) (5/2)) 3 := by
  have h := single_power_smooth (I := I) (p := 5/2) (by norm_num)
  norm_num at h
  exact h

theorem quadratic_groups {I J : Type*} [Fintype I] [Fintype J] :
    smoothRelative (grouped (powerSize (I := J) 2) (powerSize (I := I) 2))
      (halfGroupPower 2 2) univ 2 := by
  have h := group_power_smooth (I := I) (J := J) (q := 2) (s := 2) le_rfl le_rfl
  norm_num at h
  exact h

theorem algorithm_exponents {I J : Type*} [Fintype I] [Fintype J] {p : ℝ} (hp : 2 ≤ p) :
    smoothRelative (grouped (powerSize (I := J) 2) (powerSize (I := I) p))
      (halfGroupPower 2 p) univ p := by
  have h := group_power_smooth (I := I) (J := J) (q := 2) le_rfl hp
  rw [show 2+p-2 = p by ring] at h
  exact h

end Tests.OnlineGroupPowerCanary

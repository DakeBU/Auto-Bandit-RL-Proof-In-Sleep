import BanditRLProof.OnlineCountableKT

open Finset BanditRL.OnlineKT BanditRL.OnlineExperts
noncomputable section
namespace Tests.StreamCanary

def capital (i : ℕ) := (1/2:ℝ)^i
def pair (t : ℕ) : Finset ℕ := {2*t,2*t+1}
def pay (t i : ℕ) : ℝ := if i = 2*t then 0 else 1
def evenWeight (i : ℕ) : ℝ := if i % 2 = 0 then 1 else 0

theorem divergent : ¬ Summable evenWeight := by
  intro h
  have hinj : Function.Injective (fun t : ℕ => 2*t) := by
    intro s t hst
    dsimp at hst
    omega
  have hc : Summable (fun _ : ℕ => (1:ℝ)) := by
    simpa [Function.comp_def,evenWeight] using h.comp_injective hinj
  exact Set.infinite_univ (Set.Finite.of_summable_const zero_lt_one hc)

theorem new_pair (t i : ℕ) (hi : i ∈ pair t) :
    streamPlay capital 1 pair pay t i = 1/2 := by
  have fresh (j : ℕ) (hj : j ∈ pair t) : streamStake capital 1 pair pay t j = 0 := by
    have hv : visits pair t j = 0 := by
      apply sum_eq_zero
      intro k hk
      have hkt := mem_range.mp hk
      have hd : j ∉ pair k := by
        simp [pair] at hj ⊢
        omega
      exact if_neg hd
    have he := stream_clock capital 1 pair pay t j
    rw [hv] at he
    have hz : ticks (streamSlopes capital 1 pair pay j) t = 0 :=
      Nat.eq_zero_of_le_zero (by exact_mod_cast he)
    unfold streamStake skipPlay
    rw [hz]
    simp [ktPredict,ktPrefix]
  have hm : (∑ j ∈ pair t, max (streamStake capital 1 pair pay t j) 0) = 0 := by
    apply sum_eq_zero
    intro j hj
    rw [fresh j hj,max_self]
  have hcard : (pair t).card = 2 := by simp [pair]
  simp only [streamPlay,localPlay,hm,if_pos hi,hcard]
  norm_num

theorem growing_pool (T : ℕ) :
    let p := streamPlay capital 1 pair pay
    (∑ t ∈ range T, ∑ i ∈ pair t, evenWeight i * (localMean (pair t) (pay t) (p t) - pay t i)) =
      (T:ℝ)/2 ∧
    (∑' i, capital i) = 2 ∧
    Summable (fun i => charge (capital i) (evenWeight i) (visits pair T i)) ∧
    (T:ℝ)/2 ≤ (∑' i, charge (capital i) (evenWeight i) (visits pair T i)) + 2 := by
  intro p
  have hsum : Summable capital := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have ht : (∑' i, capital i) = 2 := by
    unfold capital
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hround (t : ℕ) : (∑ i ∈ pair t, evenWeight i *
      (localMean (pair t) (pay t) (p t) - pay t i)) = 1/2 := by
    have hp : p t (2*t+1) = 1/2 := new_pair _ _ (by simp [pair])
    have hw : evenWeight (2*t+1) = 0 := if_neg (by omega)
    have hv : evenWeight (2*t) = 1 := if_pos (by omega)
    simp [localMean,pair,pay,hp,hw,hv]
  have hs (t : ℕ) (_ : t < T) : (pair t).Nonempty := ⟨2*t,by simp [pair]⟩
  have hb (t : ℕ) (_ : t < T) (i : ℕ) (_ : i ∈ pair t) (j : ℕ) (_ : j ∈ pair t) :
      pay t i - pay t j ≤ 1 := by
    unfold pay
    split_ifs <;> norm_num
  have hg := (stream_results capital 1 pair pay).2
    (fun i => by unfold capital; positivity) hsum zero_lt_one T hs hb
  obtain ⟨hcharge,hcost⟩ := hg.2.2 evenWeight (by intro i; unfold evenWeight; split <;> simp)
  change (∑ t ∈ range T, ∑ i ∈ pair t, evenWeight i *
    (localMean (pair t) (pay t) (p t) - pay t i)) ≤ _ at hcost
  simp only [hround,sum_const,card_range,nsmul_eq_mul,ht,one_mul] at hcost ⊢
  exact ⟨by ring,trivial,hcharge,by linarith⟩

end Tests.StreamCanary
end

import UniqueMod3

open ArithmeticFunction

namespace A228947

/-- Residue-one simultaneous divisor strengthening: if a `2 mod 3` target `p`
satisfies `p ∣ q - 1`, then exact balance forces `p^2 ∣ 2 v_q(m) + 1`. -/
theorem unique_mod3_source_residue_target_square_dvd_factorization {m q p : ℕ}
    (hm0 : m ≠ 0) (hodd : Odd m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (huniq : mod3OnePrimes m = {q})
    (honly : ∀ r ∈ m.primeFactors, r ≠ q → m.factorization r = 1)
    (hp : p ∈ m.primeFactors) (hpmod : p % 3 = 2)
    (hdiv : p ∣ q - 1) :
    p ^ 2 ∣ 2 * m.factorization q + 1 := by
  classical
  have hpPrime := Nat.prime_of_mem_primeFactors hp
  haveI : Fact p.Prime := ⟨hpPrime⟩
  have hqmem : q ∈ mod3OnePrimes m := by
    rw [huniq]
    simp
  have hqS : q ∈ m.primeFactors := (Finset.mem_filter.mp hqmem).1
  have hqmod : q % 3 = 1 := (Finset.mem_filter.mp hqmem).2
  have hqPrime := Nat.prime_of_mem_primeFactors hqS
  have hqp : q ≠ p := by
    intro h
    subst p
    omega
  have hpq : p ≠ q := hqp.symm
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    rcases hodd with ⟨t, ht⟩
    have h2m : 2 ∣ m := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨u, hu⟩ := h2m
    omega
  have hfac1 : m.factorization p = 1 := honly p hp hpq
  have hPdiv : p ∣ supportP m := by
    unfold supportP
    exact Finset.dvd_prod_of_mem (fun r => r) hp
  have hPhiDiv : p ∣ supportPhi m := by
    unfold supportPhi
    exact dvd_trans hdiv (Finset.dvd_prod_of_mem (fun r => r - 1) hqS)
  have hSumDiv : p ∣ supportP m + supportPhi m := dvd_add hPdiv hPhiDiv
  have hfacP : 0 < (supportP m + supportPhi m).factorization p :=
    hpPrime.factorization_pos_of_dvd (supportP_add_supportPhi_ne_zero m) hSumDiv
  have hbal := weightedInSum_eq_exact_of_solution hm0 heq hp
  have hweightedGe : 2 ≤ weightedInSum m p := by
    rw [hbal, hfac1]
    omega
  have hwd := unique_mod3_source_mod_two_weighted_eq_edgeVal
    hm0 hodd heq huniq honly hp hpmod
  have hedgeVal : 2 ≤ edgeVal m q p := by
    rwa [← hwd]
  have hvalEq := padicValNat_sigma_prime_pow_of_dvd_sub_one
    (p := p) (q := q) (a := m.factorization q)
    hpPrime hqPrime hpq hp2 hdiv
  have hedgeVal' : 2 ≤ padicValNat p (2 * m.factorization q + 1) := by
    simpa only [edgeVal, hvalEq] using hedgeVal
  have hnonzero : 2 * m.factorization q + 1 ≠ 0 := by omega
  exact (padicValNat_dvd_iff_le (p := p)
    (a := 2 * m.factorization q + 1) (n := 2) hnonzero).mpr hedgeVal'

/-- Simultaneous residue-target demand: the squares of all residue-one targets
simultaneously divide `2 v_q(m) + 1`. -/
theorem unique_mod3_source_residue_targets_product_square_dvd {m q : ℕ}
    (hm0 : m ≠ 0) (hodd : Odd m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (huniq : mod3OnePrimes m = {q})
    (honly : ∀ r ∈ m.primeFactors, r ≠ q → m.factorization r = 1) :
    let T := m.primeFactors.filter (fun p => p % 3 = 2 ∧ p ∣ q - 1)
    (∏ p ∈ T, p ^ 2) ∣ 2 * m.factorization q + 1 := by
  classical
  intro T
  let N := 2 * m.factorization q + 1
  have hsingle : ∀ p ∈ T, p ^ 2 ∣ N := by
    intro p hp
    rw [Finset.mem_filter] at hp
    exact unique_mod3_source_residue_target_square_dvd_factorization
      hm0 hodd heq huniq honly hp.1 hp.2.1 hp.2.2
  have hmain : ∀ U ⊆ T, (∏ p ∈ U, p ^ 2) ∣ N := by
    intro U
    refine Finset.induction_on U ?_ ?_
    · intro _
      simp
    · intro a U haU ih hsub
      have haT : a ∈ T := hsub (Finset.mem_insert_self a U)
      have hUsub : U ⊆ T := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      have hdiva : a ^ 2 ∣ N := hsingle a haT
      have hdivU : (∏ p ∈ U, p ^ 2) ∣ N := ih hUsub
      have haPrime : Nat.Prime a := by
        have hfilter := Finset.mem_filter.mp haT
        exact Nat.prime_of_mem_primeFactors hfilter.1
      have hcop : Nat.Coprime (a ^ 2) (∏ p ∈ U, p ^ 2) := by
        have hbase : Nat.Coprime a (∏ p ∈ U, p ^ 2) := by
          refine Nat.Coprime.prod_right ?_
          intro p hpU
          have hpT := hUsub hpU
          have hpPrime : Nat.Prime p :=
            Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpT).1
          have hap : a ≠ p := by
            intro h
            subst h
            exact haU hpU
          have hnot : ¬ p ∣ a := by
            intro hpd
            have hpa : p = a := (Nat.prime_dvd_prime_iff_eq hpPrime haPrime).mp hpd
            exact hap hpa.symm
          exact hpPrime.coprime_pow_of_not_dvd hnot
        exact hbase.pow_left 2
      have hmul := hcop.mul_dvd_of_dvd_of_dvd hdiva hdivU
      simpa [Finset.prod_insert haU] using hmul
  exact hmain T (fun _ hx => hx)

/-- Capacity form of the simultaneous residue demand: the product of the squares
of all residue-one `2 mod 3` targets divides the source factor `σ(q^(2 v_q(m)))`. -/
theorem unique_mod3_source_residue_targets_product_square_dvd_sigma {m q : ℕ}
    (hm0 : m ≠ 0) (hodd : Odd m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (huniq : mod3OnePrimes m = {q})
    (honly : ∀ r ∈ m.primeFactors, r ≠ q → m.factorization r = 1) :
    let T := m.primeFactors.filter (fun p => p % 3 = 2 ∧ p ∣ q - 1)
    (∏ p ∈ T, p ^ 2) ∣ sigma 1 (q ^ (2 * m.factorization q)) := by
  classical
  intro T
  have hqmem : q ∈ mod3OnePrimes m := by
    rw [huniq]
    simp
  have hqS : q ∈ m.primeFactors := (Finset.mem_filter.mp hqmem).1
  have hqmod : q % 3 = 1 := (Finset.mem_filter.mp hqmem).2
  have hcap := source_supply_dvd_sigma hm0 hqS
  refine dvd_trans ?_ hcap
  have hfilt : T = (m.primeFactors.erase q).filter
      (fun p => p % 3 = 2 ∧ p ∣ q - 1) := by
    ext p
    simp only [T, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hp, hcond⟩
      refine ⟨⟨?_, hp⟩, hcond⟩
      intro hpq
      subst p
      have := hcond.1
      omega
    · rintro ⟨⟨_, hp⟩, hcond⟩
      exact ⟨hp, hcond⟩
  rw [hfilt, Finset.prod_filter]
  refine Finset.prod_dvd_prod_of_dvd (s := m.primeFactors.erase q)
    (fun p => if p % 3 = 2 ∧ p ∣ q - 1 then p ^ 2 else 1)
    (fun t => t ^ edgeVal m q t) ?_
  intro p hp
  by_cases hcond : p % 3 = 2 ∧ p ∣ q - 1
  · simp only [hcond, if_true]
    have hpS : p ∈ m.primeFactors := Finset.mem_of_mem_erase hp
    have hpPrime := Nat.prime_of_mem_primeFactors hpS
    have hpq : p ≠ q := by
      intro h
      subst p
      have := hcond.1
      omega
    have hfac1 : m.factorization p = 1 := honly p hpS hpq
    have hPdiv : p ∣ supportP m := by
      unfold supportP
      exact Finset.dvd_prod_of_mem (fun r => r) hpS
    have hPhiDiv : p ∣ supportPhi m := by
      unfold supportPhi
      exact dvd_trans hcond.2
        (Finset.dvd_prod_of_mem (fun r => r - 1) hqS)
    have hSumDiv : p ∣ supportP m + supportPhi m := dvd_add hPdiv hPhiDiv
    have hfacP : 0 < (supportP m + supportPhi m).factorization p :=
      hpPrime.factorization_pos_of_dvd (supportP_add_supportPhi_ne_zero m) hSumDiv
    have hbal := weightedInSum_eq_exact_of_solution hm0 heq hpS
    have hweightedGe : 2 ≤ weightedInSum m p := by
      rw [hbal, hfac1]
      omega
    have hwd := unique_mod3_source_mod_two_weighted_eq_edgeVal
      hm0 hodd heq huniq honly hpS hcond.1
    have hedgeGe : 2 ≤ edgeVal m q p := by
      rwa [← hwd]
    exact Nat.pow_dvd_pow p hedgeGe
  · simp only [hcond, if_false]
    exact one_dvd _

/-- Full simultaneous divisor requirement: the `3`-power from the unique mod-3
source balance and the squares of all residue-one `2 mod 3` targets multiply into
a divisor of `2 v_q(m) + 1`. -/
theorem unique_mod3_source_residue_product_mul_three_pow_dvd {m q : ℕ}
    (hm0 : m ≠ 0) (hodd : Odd m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (h3 : 3 ∈ m.primeFactors)
    (huniq : mod3OnePrimes m = {q})
    (honly : ∀ r ∈ m.primeFactors, r ≠ q → m.factorization r = 1) :
    let T := m.primeFactors.filter (fun p => p % 3 = 2 ∧ p ∣ q - 1)
    3 ^ (2 * m.factorization 3) * (∏ p ∈ T, p ^ 2) ∣
      2 * m.factorization q + 1 := by
  classical
  intro T
  let N := 2 * m.factorization q + 1
  have hN : N ≠ 0 := by
    dsimp [N]
    omega
  have hpow3 : 3 ^ (2 * m.factorization 3) ∣ N := by
    have hval := unique_mod3_source_weight_ge_two_mul_factorization
      hm0 heq h3 huniq
    exact (padicValNat_dvd_iff_le (p := 3) (a := N)
      (n := 2 * m.factorization 3) hN).mpr hval
  have hsq : (∏ p ∈ T, p ^ 2) ∣ N :=
    unique_mod3_source_residue_targets_product_square_dvd
      hm0 hodd heq huniq honly
  have hcop : Nat.Coprime (∏ p ∈ T, p ^ 2) (3 ^ (2 * m.factorization 3)) := by
    refine Nat.Coprime.prod_left ?_
    intro p hpT
    have hpT' := Finset.mem_filter.mp hpT
    have hpPrime := Nat.prime_of_mem_primeFactors hpT'.1
    have hpmod : p % 3 = 2 := hpT'.2.1
    have hpne3 : p ≠ 3 := by
      intro h
      subst p
      norm_num at hpmod
    have hnot3 : ¬ 3 ∣ p := by
      intro hdiv
      have h3eqp : 3 = p :=
        (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hpPrime).mp hdiv
      exact hpne3 h3eqp.symm
    have hbase : Nat.Coprime p (3 ^ (2 * m.factorization 3)) :=
      (by norm_num : Nat.Prime 3).coprime_pow_of_not_dvd hnot3
    exact hbase.pow_left 2
  have hmul := hcop.mul_dvd_of_dvd_of_dvd hsq hpow3
  simpa [Nat.mul_comm] using hmul

end A228947
import ExactBalance
import SourceCapacity

open ArithmeticFunction

namespace A228947

/-- Strengthened edge constraint: the non-`3` divisor `d ≥ 5` of `2 v_q(m)+1`
attached to an edge into `p ≡ 2 (mod 3)` is either `p` itself (residue-one case)
or an odd divisor of `p - 1` (odd-order case). -/
theorem edge_source_divisor_relation {m p q : ℕ}
    (hp : p ∈ m.primeFactors) (hq : q ∈ m.primeFactors) (hqp : q ≠ p)
    (hp2 : p ≠ 2) (hpmod : p % 3 = 2)
    (hedge : primeEdge m q p) :
    ∃ d : ℕ, 5 ≤ d ∧ Odd d ∧ ¬ 3 ∣ d ∧ d ∣ 2 * m.factorization q + 1 ∧
      (d = p ∨ d ∣ p - 1) := by
  classical
  have hpPrime := Nat.prime_of_mem_primeFactors hp
  have hqPrime := Nat.prime_of_mem_primeFactors hq
  have hcrit := (primeEdge_iff_order_dvd_or_dvd_sub_one hpPrime hqPrime hqp.symm).mp hedge
  rcases hcrit with ⟨hdiv_pq, hp_dvd_n⟩ | ⟨hnot, hdvd_n⟩
  · refine ⟨p, ?_, ?_, ?_, hp_dvd_n, Or.inl rfl⟩
    · have hp_ne3 : p ≠ 3 := by
        intro h
        subst p
        norm_num at hpmod
      have hp2le : 2 ≤ p := hpPrime.two_le
      omega
    · exact hpPrime.odd_of_ne_two hp2
    · intro h3dvd
      have h3eqp : 3 = p :=
        (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hpPrime).mp h3dvd
      norm_num [← h3eqp] at hpmod
  · have hcon := primeEdge_order_constraints_of_not_dvd_sub_one hpPrime hqPrime
      hqp.symm hnot hedge
    dsimp only at hcon
    rcases hcon with ⟨hdpos, hdge3, hdodd, hdvd_pm1, hdvd_n, hpd⟩
    refine ⟨primeOrder p q, ?_, hdodd, ?_, hdvd_n, Or.inr hdvd_pm1⟩
    · have hnot3_pm1 : ¬ 3 ∣ p - 1 := by
        intro h3
        have hpmod1 := (dvd_sub_one_iff_mod_eq_one_three hpPrime.pos).mp h3
        omega
      have hnot3_d : ¬ 3 ∣ primeOrder p q := by
        intro h3
        exact hnot3_pm1 (dvd_trans h3 hdvd_pm1)
      have hd_ne3 : primeOrder p q ≠ 3 := by
        intro hd3
        exact hnot3_d ⟨1, by omega⟩
      rcases hdodd with ⟨t, ht⟩
      omega
    · have hnot3_pm1 : ¬ 3 ∣ p - 1 := by
        intro h3
        have hpmod1 := (dvd_sub_one_iff_mod_eq_one_three hpPrime.pos).mp h3
        omega
      intro h3d
      exact hnot3_pm1 (dvd_trans h3d hdvd_pm1)

/-- For a target `p = 17`, any edge source exponent must satisfy
`17 ∣ 2 v_q(m) + 1`. -/
theorem dvd_two_mul_factorization_add_one_of_edge_to_seventeen {m p q : ℕ}
    (hp : p ∈ m.primeFactors) (hq : q ∈ m.primeFactors) (hqp : q ≠ p)
    (hp17 : p = 17) (hedge : primeEdge m q p) :
    17 ∣ 2 * m.factorization q + 1 := by
  subst p
  have h := edge_source_divisor_relation hp hq hqp (by norm_num) (by norm_num) hedge
  rcases h with ⟨d, hd5, hdodd, hdnot3, hdvd, hdrel⟩
  rcases hdrel with hdp | hddiv
  · rwa [hdp] at hdvd
  · have hdle : d ≤ 16 := Nat.le_of_dvd (by norm_num) hddiv
    rcases hdodd with ⟨t, ht⟩
    interval_cases d <;> norm_num at hd5
    all_goals try omega

/-- The strengthened closed-walk constraint: every step into a `2 mod 3` vertex
carries an odd divisor `d ≥ 5`, not divisible by `3`, dividing the source exponent
`2 v_q(m) + 1`, with `d = target` or `d ∣ target - 1`. -/
theorem walk_mod_two_divisor_constraints {m k : ℕ} {v : ℕ → ℕ}
    (hm0 : m ≠ 0) (hodd : Odd m) (hvmem : ∀ i ≤ k, v i ∈ m.primeFactors)
    (hvedge : ∀ i < k, primeEdge m (v i) (v (i + 1)))
    (i : ℕ) (hi : i < k) (hmod : v (i + 1) % 3 = 2) :
    ∃ d : ℕ, 5 ≤ d ∧ Odd d ∧ ¬ 3 ∣ d ∧
      d ∣ 2 * m.factorization (v i) + 1 ∧
        (d = v (i + 1) ∨ d ∣ v (i + 1) - 1) := by
  classical
  have hp : v (i + 1) ∈ m.primeFactors := hvmem (i + 1) (by omega)
  have hq : v i ∈ m.primeFactors := hvmem i (by omega)
  have hpPrime := Nat.prime_of_mem_primeFactors hp
  have hne : v i ≠ v (i + 1) := by
    intro heq
    have hself : primeEdge m (v (i + 1)) (v (i + 1)) := by
      simpa only [heq] using hvedge i hi
    exact primeEdge_ne_self_of_prime hpPrime hself
  have hp2 : v (i + 1) ≠ 2 := by
    intro h2
    have h2S : (2 : ℕ) ∈ m.primeFactors := by
      simpa only [h2] using hp
    have h2m : 2 ∣ m := Nat.dvd_of_mem_primeFactors h2S
    rcases hodd with ⟨t, ht⟩
    obtain ⟨u, hu⟩ := h2m
    omega
  exact edge_source_divisor_relation hp hq hne hp2 hmod (hvedge i hi)

/-- An edge into an odd prime `p ≡ 2 (mod 3)` forces `2 v_q(m) + 1` to have an
odd divisor `d ≥ 5` not divisible by `3`. -/
theorem edge_source_has_nonthree_divisor_ge_five {m p q : ℕ}
    (hp : p ∈ m.primeFactors) (hq : q ∈ m.primeFactors) (hqp : q ≠ p)
    (hp2 : p ≠ 2) (hpmod : p % 3 = 2)
    (hedge : primeEdge m q p) :
    ∃ d : ℕ, 5 ≤ d ∧ ¬ 3 ∣ d ∧ d ∣ 2 * m.factorization q + 1 := by
  classical
  have hpPrime := Nat.prime_of_mem_primeFactors hp
  have hqPrime := Nat.prime_of_mem_primeFactors hq
  have hcrit := (primeEdge_iff_order_dvd_or_dvd_sub_one hpPrime hqPrime hqp.symm).mp hedge
  rcases hcrit with ⟨hdiv_pq, hp_dvd_n⟩ | ⟨hnot, hdvd_n⟩
  · refine ⟨p, ?_, ?_, hp_dvd_n⟩
    · have hp_ne3 : p ≠ 3 := by
        intro h
        subst p
        norm_num at hpmod
      have hp2le : 2 ≤ p := hpPrime.two_le
      omega
    · intro h3dvd
      have h3eqp : 3 = p :=
        (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hpPrime).mp h3dvd
      norm_num [← h3eqp] at hpmod
  · have hcon := primeEdge_order_constraints_of_not_dvd_sub_one hpPrime hqPrime
      hqp.symm hnot hedge
    dsimp only at hcon
    rcases hcon with ⟨hdpos, hdge3, hdodd, hdvd_pm1, hdvd_n, hpd⟩
    refine ⟨primeOrder p q, ?_, ?_, hdvd_n⟩
    · have hnot3_pm1 : ¬ 3 ∣ p - 1 := by
        intro h3
        have hpmod1 := (dvd_sub_one_iff_mod_eq_one_three hpPrime.pos).mp h3
        omega
      have hnot3_d : ¬ 3 ∣ primeOrder p q := by
        intro h3
        exact hnot3_pm1 (dvd_trans h3 hdvd_pm1)
      have hd_ne3 : primeOrder p q ≠ 3 := by
        intro hd3
        exact hnot3_d ⟨1, by omega⟩
      rcases hdodd with ⟨t, ht⟩
      omega
    · have hnot3_pm1 : ¬ 3 ∣ p - 1 := by
        intro h3
        have hpmod1 := (dvd_sub_one_iff_mod_eq_one_three hpPrime.pos).mp h3
        omega
      intro h3d
      exact hnot3_pm1 (dvd_trans h3d hdvd_pm1)

/-- If the unique `1 mod 3` support prime is `q`, the forced H5b residue condition
forces `v_q(m) ≡ 1 (mod 3)`. -/
theorem unique_mod3_source_factorization_mod_three {m q : ℕ}
    (huniq : mod3OnePrimes m = {q})
    (hforced : ∃ p ∈ m.primeFactors, p % 3 = 1 ∧ m.factorization p % 3 = 1) :
    m.factorization q % 3 = 1 := by
  classical
  obtain ⟨p, hpS, hpmod, hpfac⟩ := hforced
  have hpfilter : p ∈ mod3OnePrimes m := Finset.mem_filter.mpr ⟨hpS, hpmod⟩
  rw [huniq] at hpfilter
  have hpq : p = q := by simpa using hpfilter
  rw [← hpq]
  exact hpfac

/-- With unique `1 mod 3` support prime `q`, every other support prime except `3`
is `2 mod 3`. -/
theorem unique_mod3_other_primes_mod_two {m q p : ℕ}
    (huniq : mod3OnePrimes m = {q})
    (hp : p ∈ m.primeFactors) (hp3 : p ≠ 3) (hpq : p ≠ q) :
    p % 3 = 2 := by
  classical
  have hpPrime := Nat.prime_of_mem_primeFactors hp
  have hpmodlt : p % 3 < 3 := Nat.mod_lt p (by norm_num)
  have hpmod_ne0 : p % 3 ≠ 0 := by
    intro h0
    have h3dvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have h3eqp : 3 = p :=
      (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hpPrime).mp h3dvd
    exact hp3 h3eqp.symm
  have hpmod_ne1 : p % 3 ≠ 1 := by
    intro h1
    have hpfilter : p ∈ mod3OnePrimes m := Finset.mem_filter.mpr ⟨hp, h1⟩
    rw [huniq] at hpfilter
    have hpq' : p = q := by simpa using hpfilter
    exact hpq hpq'
  omega

/-- If only `q` is non-squarefree among support primes outside `q` itself, every
`2 mod 3` support prime must receive an edge from `q`. -/
theorem unique_mod3_source_supplies_mod_two_if_only_nonsquarefree {m q p : ℕ}
    (hm0 : m ≠ 0) (hodd : Odd m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (huniq : mod3OnePrimes m = {q})
    (honly : ∀ r ∈ m.primeFactors, r ≠ q → m.factorization r = 1)
    (hp : p ∈ m.primeFactors) (hpmod : p % 3 = 2) :
    primeEdge m q p := by
  classical
  have hqmem : q ∈ mod3OnePrimes m := by
    rw [huniq]
    simp
  have hqS : q ∈ m.primeFactors := (Finset.mem_filter.mp hqmem).1
  have hqmod : q % 3 = 1 := (Finset.mem_filter.mp hqmem).2
  obtain ⟨s, hsS, hsp, hedge⟩ := exists_in_ne_of_solution hodd heq hp
  have hprop : 2 ≤ m.factorization s :=
    source_factorization_ge_two_of_mod_two_target hm0 hp hsS hsp hedge hpmod
  by_cases hsq : s = q
  · subst s
    exact hedge
  · have hfac1 : m.factorization s = 1 := honly s hsS hsq
    omega

/-- Under the unique `1 mod 3` source and the condition that it is the only
non-squarefree support prime, every `2 mod 3` target imposes a non-`3` divisor
`d ≥ 5` on `2 v_q(m) + 1`. -/
theorem unique_mod3_source_nonthree_divisor {m q p : ℕ}
    (hm0 : m ≠ 0) (hodd : Odd m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (huniq : mod3OnePrimes m = {q})
    (honly : ∀ r ∈ m.primeFactors, r ≠ q → m.factorization r = 1)
    (hp : p ∈ m.primeFactors) (hpmod : p % 3 = 2) :
    ∃ d : ℕ, 5 ≤ d ∧ ¬ 3 ∣ d ∧ d ∣ 2 * m.factorization q + 1 := by
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    rcases hodd with ⟨t, ht⟩
    have h2m : 2 ∣ m := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨u, hu⟩ := h2m
    omega
  have hedge := unique_mod3_source_supplies_mod_two_if_only_nonsquarefree
    hm0 hodd heq huniq honly hp hpmod
  have hqmem : q ∈ mod3OnePrimes m := by
    rw [huniq]
    simp
  have hqS : q ∈ m.primeFactors := (Finset.mem_filter.mp hqmem).1
  have hqmod : q % 3 = 1 := (Finset.mem_filter.mp hqmem).2
  have hqp : q ≠ p := by
    intro h
    subst p
    omega
  exact edge_source_has_nonthree_divisor_ge_five hp hqS hqp hp2 hpmod hedge

/-- When `3` has exponent one, it cannot send an edge to an odd `2 mod 3` prime. -/
theorem three_no_edge_to_mod_two_of_factorization_one {m p : ℕ}
    (h3 : 3 ∈ m.primeFactors) (hp : p ∈ m.primeFactors)
    (hp2 : p ≠ 2) (hpmod : p % 3 = 2)
    (ha3 : m.factorization 3 = 1) :
    ¬ primeEdge m 3 p := by
  intro hedge
  have h3p : 3 ≠ p := by
    intro h
    subst p
    norm_num at hpmod
  have hdiv := edge_source_has_nonthree_divisor_ge_five hp h3 h3p hp2 hpmod hedge
  rcases hdiv with ⟨d, hd5, hdnot3, hdvd⟩
  rw [ha3] at hdvd
  have hdle : d ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
  omega

/-- Sharpened unique-source constraint with target arithmetic: if `q` is the
unique `1 mod 3` support prime and the only non-squarefree support prime, then for
every `2 mod 3` target `p` there is a divisor `d ≥ 5` of `2 v_q(m) + 1` with
`d = p` or `d ∣ p - 1`, and the full product `d * 3^(2 v_3(m))` divides
`2 v_q(m) + 1`. -/
theorem unique_mod3_source_target_divisor_relation {m q p : ℕ}
    (hm0 : m ≠ 0) (hodd : Odd m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (h3 : 3 ∈ m.primeFactors)
    (huniq : mod3OnePrimes m = {q})
    (honly : ∀ r ∈ m.primeFactors, r ≠ q → m.factorization r = 1)
    (hp : p ∈ m.primeFactors) (hpmod : p % 3 = 2) :
    ∃ d : ℕ, 5 ≤ d ∧ Odd d ∧ ¬ 3 ∣ d ∧
      d ∣ 2 * m.factorization q + 1 ∧ (d = p ∨ d ∣ p - 1) ∧
      d * 3 ^ (2 * m.factorization 3) ∣ 2 * m.factorization q + 1 := by
  classical
  have hp2 : p ≠ 2 := by
    intro h
    subst p
    rcases hodd with ⟨t, ht⟩
    have h2m : 2 ∣ m := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨u, hu⟩ := h2m
    omega
  have hqmem : q ∈ mod3OnePrimes m := by
    rw [huniq]
    simp
  have hqS : q ∈ m.primeFactors := (Finset.mem_filter.mp hqmem).1
  have hqmod : q % 3 = 1 := (Finset.mem_filter.mp hqmem).2
  have hqp : q ≠ p := by
    intro h
    subst p
    omega
  have hedge := unique_mod3_source_supplies_mod_two_if_only_nonsquarefree
    hm0 hodd heq huniq honly hp hpmod
  obtain ⟨d, hd5, hdodd, hdnot3, hdvd, hdrel⟩ :=
    edge_source_divisor_relation hp hqS hqp hp2 hpmod hedge
  have hpow_dvd : 3 ^ (2 * m.factorization 3) ∣ 2 * m.factorization q + 1 := by
    have hnz : 2 * m.factorization q + 1 ≠ 0 := by omega
    exact (padicValNat_dvd_iff_le (p := 3)
      (a := 2 * m.factorization q + 1) (n := 2 * m.factorization 3) hnz).mpr
        (unique_mod3_source_weight_ge_two_mul_factorization hm0 heq h3 huniq)
  have hcop : Nat.Coprime d (3 ^ (2 * m.factorization 3)) :=
    Nat.Prime.coprime_pow_of_not_dvd (by norm_num : Nat.Prime 3) hdnot3
  have hprod : d * 3 ^ (2 * m.factorization 3) ∣ 2 * m.factorization q + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hdvd hpow_dvd
  exact ⟨d, hd5, hdodd, hdnot3, hdvd, hdrel, hprod⟩

/-- If `17` is a support prime in the unique-source single-non-squarefree case,
then `17 * 3^(2 v_3(m)) ∣ 2 v_q(m) + 1`. -/
theorem unique_mod3_source_seventeen_product_dvd {m q : ℕ}
    (hm0 : m ≠ 0) (hodd : Odd m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (h3 : 3 ∈ m.primeFactors)
    (huniq : mod3OnePrimes m = {q})
    (honly : ∀ r ∈ m.primeFactors, r ≠ q → m.factorization r = 1)
    (h17 : 17 ∈ m.primeFactors) :
    17 * 3 ^ (2 * m.factorization 3) ∣ 2 * m.factorization q + 1 := by
  classical
  obtain ⟨d, hd5, hdodd, hdnot3, hdvd, hdrel, hprod⟩ :=
    unique_mod3_source_target_divisor_relation hm0 hodd heq h3 huniq honly h17 (by norm_num)
  rcases hdrel with hdp | hddiv
  · simpa [hdp] using hprod
  · have hdle : d ≤ 16 := Nat.le_of_dvd (by norm_num) hddiv
    rcases hdodd with ⟨t, ht⟩
    interval_cases d <;> norm_num at hd5
    all_goals try omega

/-- Capacity form in the unique-source single-non-squarefree case: the product of
all `2 mod 3` support primes must divide `σ(q^(2 v_q(m)))`. -/
theorem unique_mod3_source_mod_two_product_dvd_sigma {m q : ℕ}
    (hm0 : m ≠ 0) (hodd : Odd m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (huniq : mod3OnePrimes m = {q})
    (honly : ∀ r ∈ m.primeFactors, r ≠ q → m.factorization r = 1) :
    (∏ p ∈ m.primeFactors.filter (fun p => p % 3 = 2), p) ∣
      sigma 1 (q ^ (2 * m.factorization q)) := by
  classical
  have hqmem : q ∈ mod3OnePrimes m := by
    rw [huniq]
    simp
  have hqS : q ∈ m.primeFactors := (Finset.mem_filter.mp hqmem).1
  have hqmod : q % 3 = 1 := (Finset.mem_filter.mp hqmem).2
  have hqPrime := Nat.prime_of_mem_primeFactors hqS
  have hcap := source_supply_dvd_sigma hm0 hqS
  refine dvd_trans ?_ hcap
  have hfilt : m.primeFactors.filter (fun p => p % 3 = 2) =
      (m.primeFactors.erase q).filter (fun p => p % 3 = 2) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hp, hp2⟩
      refine ⟨⟨?_, hp⟩, hp2⟩
      intro hpq
      subst p
      omega
    · rintro ⟨⟨_, hp⟩, hp2⟩
      exact ⟨hp, hp2⟩
  rw [hfilt, Finset.prod_filter]
  refine Finset.prod_dvd_prod_of_dvd (s := m.primeFactors.erase q)
    (fun p => if p % 3 = 2 then p else 1)
    (fun t => t ^ edgeVal m q t) ?_
  intro p hp
  by_cases hp2 : p % 3 = 2
  · simp only [hp2, if_true]
    have hpS : p ∈ m.primeFactors := Finset.mem_of_mem_erase hp
    have hedge := unique_mod3_source_supplies_mod_two_if_only_nonsquarefree
      hm0 hodd heq huniq honly hpS hp2
    have hpPrime := Nat.prime_of_mem_primeFactors hpS
    have hpos : 0 < edgeVal m q p :=
      (primeEdge_iff_edgeVal_pos hpPrime hqPrime.ne_zero).mp hedge
    simpa using Nat.pow_dvd_pow p hpos
  · simp only [hp2, if_false]
    exact one_dvd _

/-- Capacity-ratio-ready numerical inequality: under the unique-source and
single-non-squarefree hypotheses, the product of all `2 mod 3` support primes
satisfies `(q - 1) * ∏ p < q^(2 v_q(m) + 1)`. -/
theorem unique_mod3_source_mod_two_product_bound {m q : ℕ}
    (hm0 : m ≠ 0) (hodd : Odd m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (huniq : mod3OnePrimes m = {q})
    (honly : ∀ r ∈ m.primeFactors, r ≠ q → m.factorization r = 1) :
    (q - 1) * (∏ p ∈ m.primeFactors.filter (fun p => p % 3 = 2), p) <
      q ^ (2 * m.factorization q + 1) := by
  classical
  have hqmem : q ∈ mod3OnePrimes m := by
    rw [huniq]
    simp
  have hqS : q ∈ m.primeFactors := (Finset.mem_filter.mp hqmem).1
  have hqPrime := Nat.prime_of_mem_primeFactors hqS
  have hpos : 0 < sigma 1 (q ^ (2 * m.factorization q)) :=
    ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hqPrime.ne_zero)
  have hle : (∏ p ∈ m.primeFactors.filter (fun p => p % 3 = 2), p) ≤
      sigma 1 (q ^ (2 * m.factorization q)) :=
    Nat.le_of_dvd hpos
      (unique_mod3_source_mod_two_product_dvd_sigma hm0 hodd heq huniq honly)
  have hgeom := geom_mul_sub_one (q := q) (n := 2 * m.factorization q + 1)
    hqPrime.one_le
  have hsig : sigma 1 (q ^ (2 * m.factorization q)) =
      ∑ i ∈ Finset.range (2 * m.factorization q + 1), q ^ i := by
    rw [sigma_one_apply_prime_pow hqPrime]
  have hlt : (q - 1) * sigma 1 (q ^ (2 * m.factorization q)) <
      q ^ (2 * m.factorization q + 1) := by
    rw [hsig, ← hgeom]
    omega
  exact lt_of_le_of_lt (Nat.mul_le_mul_left (q - 1) hle) hlt

/-- In the unique-source, single-non-squarefree-source case, the `2 mod 3` target
forces a factor `5 * 3^(2 v_3(m))` to divide `2 v_q(m) + 1`. -/
theorem unique_mod3_source_mul_five_pow_le {m q p : ℕ}
    (hm0 : m ≠ 0) (hodd : Odd m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (h3 : 3 ∈ m.primeFactors)
    (huniq : mod3OnePrimes m = {q})
    (honly : ∀ r ∈ m.primeFactors, r ≠ q → m.factorization r = 1)
    (hp : p ∈ m.primeFactors) (hpmod : p % 3 = 2) :
    5 * 3 ^ (2 * m.factorization 3) ≤ 2 * m.factorization q + 1 := by
  rcases unique_mod3_source_nonthree_divisor hm0 hodd heq huniq honly hp hpmod with
    ⟨d, hd5, hdnot3, hdvd⟩
  have hpowdvd :=
    (unique_mod3_source_pow_le hm0 heq h3 huniq :
      3 ^ (2 * m.factorization 3) ≤ 2 * m.factorization q + 1)
  have hpow_dvd : 3 ^ (2 * m.factorization 3) ∣ 2 * m.factorization q + 1 := by
    have hnz : 2 * m.factorization q + 1 ≠ 0 := by omega
    exact (padicValNat_dvd_iff_le (p := 3)
      (a := 2 * m.factorization q + 1) (n := 2 * m.factorization 3) hnz).mpr
        (unique_mod3_source_weight_ge_two_mul_factorization hm0 heq h3 huniq)
  have hcop : Nat.Coprime d (3 ^ (2 * m.factorization 3)) :=
    Nat.Prime.coprime_pow_of_not_dvd (by norm_num : Nat.Prime 3) hdnot3
  have hprod : d * 3 ^ (2 * m.factorization 3) ∣ 2 * m.factorization q + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hdvd hpow_dvd
  have hleprod : d * 3 ^ (2 * m.factorization 3) ≤ 2 * m.factorization q + 1 :=
    Nat.le_of_dvd (by omega) hprod
  have hfive : 5 * 3 ^ (2 * m.factorization 3) ≤ d * 3 ^ (2 * m.factorization 3) :=
    Nat.mul_le_mul_right _ hd5
  exact le_trans hfive hleprod

/-- For any `2 mod 3` target in the unique-source single-non-squarefree case,
the total incoming weight comes solely from `q`. -/
theorem unique_mod3_source_mod_two_weighted_eq_edgeVal {m q p : ℕ}
    (hm0 : m ≠ 0) (hodd : Odd m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (huniq : mod3OnePrimes m = {q})
    (honly : ∀ r ∈ m.primeFactors, r ≠ q → m.factorization r = 1)
    (hp : p ∈ m.primeFactors) (hpmod : p % 3 = 2) :
    weightedInSum m p = edgeVal m q p := by
  classical
  have hqmem : q ∈ mod3OnePrimes m := by
    rw [huniq]
    simp
  have hqS : q ∈ m.primeFactors := (Finset.mem_filter.mp hqmem).1
  have hqmod : q % 3 = 1 := (Finset.mem_filter.mp hqmem).2
  have hpPrime := Nat.prime_of_mem_primeFactors hp
  have hqp : q ≠ p := by
    intro h
    subst p
    omega
  unfold weightedInSum
  rw [Finset.sum_eq_single q]
  · intro s hsS hsq
    have hsPrime := Nat.prime_of_mem_primeFactors hsS
    by_contra hne
    have hpos : 0 < edgeVal m s p := Nat.pos_of_ne_zero hne
    have hedge : primeEdge m s p :=
      (primeEdge_iff_edgeVal_pos hpPrime hsPrime.ne_zero).mpr hpos
    have hsp : s ≠ p := by
      intro h
      subst s
      exact primeEdge_ne_self_of_prime hpPrime hedge
    by_cases hs3 : s = 3
    · subst s
      have h3S : 3 ∈ m.primeFactors := hsS
      have h3q : 3 ≠ q := by
        intro h
        subst q
        norm_num at hqmod
      have ha3 : m.factorization 3 = 1 := honly 3 h3S h3q
      have hp2 : p ≠ 2 := by
        intro h
        subst p
        rcases hodd with ⟨t, ht⟩
        have h2m : 2 ∣ m := Nat.dvd_of_mem_primeFactors hp
        obtain ⟨u, hu⟩ := h2m
        omega
      exact three_no_edge_to_mod_two_of_factorization_one h3S hp hp2 hpmod ha3 hedge
    · have hsmod : s % 3 = 2 :=
        unique_mod3_other_primes_mod_two huniq hsS hs3 hsq
      have hfac1 : m.factorization s = 1 := honly s hsS hsq
      have hp3 : p ≠ 3 := by
        intro h
        subst p
        norm_num at hpmod
      have htarget1 : p % 3 = 1 :=
        target_mod3_one_of_source_squarefree_edge hp hsS hsp hedge hfac1 hp3
      omega
  · intro hnot
    exact absurd hqS hnot

/-- Clean-vertex version: at any clean `2 mod 3` support prime, the unique
`1 mod 3` source supplies the entire exact weight `2 v_p(m) - 1`. -/
theorem unique_mod3_source_clean_mod_two_supply_eq {m q p : ℕ}
    (hm0 : m ≠ 0) (hodd : Odd m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (huniq : mod3OnePrimes m = {q})
    (honly : ∀ r ∈ m.primeFactors, r ≠ q → m.factorization r = 1)
    (hp : p ∈ m.primeFactors) (hpmod : p % 3 = 2)
    (hclean : ∀ r ∈ m.primeFactors, r ≠ p → ¬ p ∣ r - 1) :
    edgeVal m q p = 2 * m.factorization p - 1 := by
  classical
  have hbal := weightedInSum_eq_two_mul_factorization_sub_one_of_clean hm0 heq hp hclean
  have hqmem : q ∈ mod3OnePrimes m := by
    rw [huniq]
    simp
  have hqS : q ∈ m.primeFactors := (Finset.mem_filter.mp hqmem).1
  have hqmod : q % 3 = 1 := (Finset.mem_filter.mp hqmem).2
  have hpPrime := Nat.prime_of_mem_primeFactors hp
  have hqp : q ≠ p := by
    intro h
    subst p
    omega
  have hsum : weightedInSum m p = edgeVal m q p := by
    unfold weightedInSum
    rw [Finset.sum_eq_single q]
    · intro s hsS hsq
      have hsPrime := Nat.prime_of_mem_primeFactors hsS
      by_contra hne
      have hpos : 0 < edgeVal m s p := Nat.pos_of_ne_zero hne
      have hedge : primeEdge m s p :=
        (primeEdge_iff_edgeVal_pos hpPrime hsPrime.ne_zero).mpr hpos
      have hsp : s ≠ p := by
        intro h
        subst s
        exact primeEdge_ne_self_of_prime hpPrime hedge
      by_cases hs3 : s = 3
      · subst s
        have h3S : 3 ∈ m.primeFactors := hsS
        have h3q : 3 ≠ q := by
          intro h
          subst q
          norm_num at hqmod
        have ha3 : m.factorization 3 = 1 := honly 3 h3S h3q
        have hp2 : p ≠ 2 := by
          intro h
          subst p
          rcases hodd with ⟨t, ht⟩
          have h2m : 2 ∣ m := Nat.dvd_of_mem_primeFactors hp
          obtain ⟨u, hu⟩ := h2m
          omega
        exact three_no_edge_to_mod_two_of_factorization_one h3S hp hp2 hpmod ha3 hedge
      · have hsmod : s % 3 = 2 :=
          unique_mod3_other_primes_mod_two huniq hsS hs3 hsq
        have hfac1 : m.factorization s = 1 := honly s hsS hsq
        have hp3 : p ≠ 3 := by
          intro h
          subst p
          norm_num at hpmod
        have htarget1 : p % 3 = 1 :=
          target_mod3_one_of_source_squarefree_edge hp hsS hsp hedge hfac1 hp3
        omega
    · intro hnot
      exact absurd hqS hnot
  omega

/-- At a largest support prime `R ≡ 2 (mod 3)`, in the unique-source
single-non-squarefree case, the entire incoming weight is supplied by `q` and
equals `2 v_R(m) - 1`. -/
theorem unique_mod3_source_largest_mod_two_supply_eq {m q R : ℕ}
    (hm0 : m ≠ 0) (hodd : Odd m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (huniq : mod3OnePrimes m = {q})
    (honly : ∀ r ∈ m.primeFactors, r ≠ q → m.factorization r = 1)
    (hR : R ∈ m.primeFactors) (hRmod : R % 3 = 2)
    (hmax : ∀ p ∈ m.primeFactors, p ≤ R) :
    edgeVal m q R = 2 * m.factorization R - 1 := by
  classical
  have hbal := weightedInSum_eq_two_mul_factorization_sub_one_of_max hm0 heq hR hmax
  have hqmem : q ∈ mod3OnePrimes m := by
    rw [huniq]
    simp
  have hqS : q ∈ m.primeFactors := (Finset.mem_filter.mp hqmem).1
  have hqmod : q % 3 = 1 := (Finset.mem_filter.mp hqmem).2
  have hRprime := Nat.prime_of_mem_primeFactors hR
  have hqPrime := Nat.prime_of_mem_primeFactors hqS
  have hqR : q ≠ R := by
    intro h
    subst R
    omega
  have hsum : weightedInSum m R = edgeVal m q R := by
    unfold weightedInSum
    rw [Finset.sum_eq_single q]
    · intro s hsS hsq
      have hsPrime := Nat.prime_of_mem_primeFactors hsS
      by_contra hne
      have hpos : 0 < edgeVal m s R := Nat.pos_of_ne_zero hne
      have hedge : primeEdge m s R :=
        (primeEdge_iff_edgeVal_pos hRprime hsPrime.ne_zero).mpr hpos
      have hsR : s ≠ R := by
        intro h
        subst s
        exact primeEdge_ne_self_of_prime hRprime hedge
      by_cases hs3 : s = 3
      · subst s
        have h3S : 3 ∈ m.primeFactors := hsS
        have h3q : 3 ≠ q := by
          intro h
          subst q
          norm_num at hqmod
        have ha3 : m.factorization 3 = 1 := honly 3 h3S h3q
        have hR2 : R ≠ 2 := by
          intro h
          subst R
          rcases hodd with ⟨t, ht⟩
          have h2m : 2 ∣ m := Nat.dvd_of_mem_primeFactors hR
          obtain ⟨u, hu⟩ := h2m
          omega
        exact three_no_edge_to_mod_two_of_factorization_one h3S hR hR2 hRmod ha3 hedge
      · have hsmod : s % 3 = 2 :=
          unique_mod3_other_primes_mod_two huniq hsS hs3 hsq
        have hfac1 : m.factorization s = 1 := honly s hsS hsq
        have hR3 : R ≠ 3 := by
          intro h
          subst R
          norm_num at hRmod
        have htarget1 : R % 3 = 1 :=
          target_mod3_one_of_source_squarefree_edge hR hsS hsR hedge hfac1 hR3
        omega
    · intro hnot
      exact absurd hqS hnot
  omega

/-- If the largest support prime `R ≡ 2 (mod 3)` is squarefree, then it cannot
divide the source exponent `2 v_q(m) + 1`. Indeed the exact incoming weight is
`1`, so in the LTE decomposition the `R`-adic contribution from `2 v_q(m)+1`
must vanish. -/
theorem unique_mod3_source_largest_squarefree_not_dvd_factorization {m q R : ℕ}
    (hm0 : m ≠ 0) (hodd : Odd m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (huniq : mod3OnePrimes m = {q})
    (honly : ∀ r ∈ m.primeFactors, r ≠ q → m.factorization r = 1)
    (hR : R ∈ m.primeFactors) (hRmod : R % 3 = 2)
    (hmax : ∀ p ∈ m.primeFactors, p ≤ R)
    (hRfac : m.factorization R = 1) :
    ¬ R ∣ 2 * m.factorization q + 1 := by
  classical
  have hRprime := Nat.prime_of_mem_primeFactors hR
  have hqmem : q ∈ mod3OnePrimes m := by
    rw [huniq]
    simp
  have hqS : q ∈ m.primeFactors := (Finset.mem_filter.mp hqmem).1
  have hqmod : q % 3 = 1 := (Finset.mem_filter.mp hqmem).2
  have hqPrime := Nat.prime_of_mem_primeFactors hqS
  have hqR : q ≠ R := by
    intro h
    subst R
    omega
  have hqLt : q < R := by
    have hle := hmax q hqS
    omega
  have hq1 : 1 ≤ q - 1 := by
    have := hqPrime.two_le
    omega
  have hnot : ¬ R ∣ q - 1 := by
    intro hdvd
    have hle := Nat.le_of_dvd (by omega : 0 < q - 1) hdvd
    omega
  have hR2 : R ≠ 2 := by
    intro h
    subst R
    rcases hodd with ⟨t, ht⟩
    have h2m : 2 ∣ m := Nat.dvd_of_mem_primeFactors hR
    obtain ⟨u, hu⟩ := h2m
    omega
  have hedge : primeEdge m q R :=
    unique_mod3_source_supplies_mod_two_if_only_nonsquarefree
      hm0 hodd heq huniq honly hR hRmod
  have hweight : edgeVal m q R = 1 := by
    have := unique_mod3_source_largest_mod_two_supply_eq hm0 hodd heq huniq honly
      hR hRmod hmax
    omega
  have hlt := edgeVal_eq_order_weight_of_not_dvd_sub_one hRprime hR2 hqPrime
    hqR.symm hnot hedge
  have hcon := primeEdge_order_constraints_of_not_dvd_sub_one hRprime hqPrime
    hqR.symm hnot hedge
  dsimp only at hcon
  rcases hcon with ⟨hdpos, -, -, hdvd_pm1, hdvd_n, hpd⟩
  have hsum := hlt
  rw [hweight] at hsum
  haveI : Fact R.Prime := ⟨hRprime⟩
  obtain ⟨k, hk⟩ := hdvd_n
  intro hRdiv
  have hRprod' : R ∣ primeOrder R q * k := by
    rw [← hk]
    exact hRdiv
  have hRnotd : ¬ R ∣ primeOrder R q := by
    intro hRd
    have hle := Nat.le_of_dvd hdpos hRd
    have hle2 := Nat.le_of_dvd (by have := hRprime.two_le; omega : 0 < R - 1) hdvd_pm1
    omega
  have hRk : R ∣ k := by
    rcases hRprime.prime.dvd_mul.mp hRprod' with hRd | hRk
    · exact absurd hRd hRnotd
    · exact hRk
  have hquot : (2 * m.factorization q + 1) / primeOrder R q = k := by
    rw [hk, Nat.mul_div_cancel_left _ hdpos]
  have hkpos : k ≠ 0 := by
    intro hk0
    have hkzero : 2 * m.factorization q + 1 = 0 := by
      have h := hk
      rw [hk0, Nat.mul_zero] at h
      exact h
    omega
  have hpadpos : 0 < padicValNat R k := by
    have hiff := padicValNat_dvd_iff_le (p := R) (a := k) (n := 1) hkpos
    rw [pow_one] at hiff
    exact hiff.mp hRk
  have hpowpos : q ^ primeOrder R q - 1 ≠ 0 := by
    have hq2 : 2 ≤ q := hqPrime.two_le
    have hpowge : 2 ≤ q ^ primeOrder R q := by
      calc 2 ≤ q := hq2
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ primeOrder R q := Nat.pow_le_pow_right (by omega) hdpos
    omega
  have hpadpow : 0 < padicValNat R (q ^ primeOrder R q - 1) := by
    have hiff := padicValNat_dvd_iff_le (p := R)
      (a := q ^ primeOrder R q - 1) (n := 1) hpowpos
    rw [pow_one] at hiff
    exact hiff.mp hpd
  rw [hquot] at hsum
  omega

end A228947
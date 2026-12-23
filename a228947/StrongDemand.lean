import ValuationGraph

open ArithmeticFunction

namespace A228947

lemma pow_factorization_le_totient_sq {m p : ℕ} (hm0 : m ≠ 0)
    (hp : p ∈ m.primeFactors) :
    p ^ (2 * m.factorization p - 1) ∣ Nat.totient (m ^ 2) := by
  classical
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hprimeFactors_eq : (m ^ 2).primeFactors = m.primeFactors := by
    rw [Nat.primeFactors_pow m (by norm_num : (2 : ℕ) ≠ 0)]
  have hp2 : p ∈ (m ^ 2).primeFactors := by
    rw [hprimeFactors_eq]
    exact hp
  have hfacpow : ∀ q ∈ (m ^ 2).primeFactors,
      (m ^ 2).factorization q = 2 * m.factorization q := by
    intro q hq
    rw [Nat.factorization_pow]
    simp
  have htot := Nat.totient_eq_prod_factorization hm2
  rw [Nat.prod_factorization_eq_prod_primeFactors] at htot
  rw [htot]
  let f : ℕ → ℕ := fun q =>
    q ^ ((m ^ 2).factorization q - 1) * (q - 1)
  have hfpos : ∀ q ∈ (m ^ 2).primeFactors, f q ≠ 0 := by
    intro q hq
    have hqprime := Nat.prime_of_mem_primeFactors hq
    have hqexp : 0 < (m ^ 2).factorization q :=
      hqprime.factorization_pos_of_dvd hm2 (Nat.dvd_of_mem_primeFactors hq)
    have hqpow : q ^ ((m ^ 2).factorization q - 1) ≠ 0 :=
      pow_ne_zero _ hqprime.ne_zero
    have hqm1 : q - 1 ≠ 0 := by
      have := hqprime.two_le
      omega
    exact mul_ne_zero hqpow hqm1
  have hdvd_factor : p ^ (2 * m.factorization p - 1) ∣ f p := by
    dsimp [f]
    rw [hfacpow p hp2]
    exact dvd_mul_of_dvd_left (by rfl) (p - 1)
  exact dvd_trans hdvd_factor (Finset.dvd_prod_of_mem f hp2)

lemma pow_two_mul_factorization_sub_one_dvd_sigma_sq {m p : ℕ}
    (hm0 : m ≠ 0) (hp : p ∈ m.primeFactors)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    p ^ (2 * m.factorization p - 1) ∣ sigma 1 (m ^ 2) := by
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hdvd_m : p ^ (2 * m.factorization p) ∣ m ^ 2 := by
    rw [hprime.pow_dvd_iff_le_factorization hm2]
    rw [Nat.factorization_pow]
    simp
  have hdvd_m' : p ^ (2 * m.factorization p - 1) ∣ m ^ 2 := by
    have hle : 2 * m.factorization p - 1 ≤ 2 * m.factorization p := by
      have hpos := hprime.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hp)
      have : 1 ≤ m.factorization p := hpos
      omega
    exact dvd_trans (pow_dvd_pow p hle) hdvd_m
  have hdvd_phi := pow_factorization_le_totient_sq hm0 hp
  rw [heq]
  exact dvd_add hdvd_m' hdvd_phi

lemma pow_two_mul_factorization_dvd_totient_sq_of_dvd_sub_one {m p q : ℕ}
    (hm0 : m ≠ 0) (hp : p ∈ m.primeFactors) (hq : q ∈ m.primeFactors)
    (hqp : q ≠ p) (hdiv : p ∣ q - 1) :
    p ^ (2 * m.factorization p) ∣ Nat.totient (m ^ 2) := by
  classical
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hprimeFactors_eq : (m ^ 2).primeFactors = m.primeFactors := by
    rw [Nat.primeFactors_pow m (by norm_num : (2 : ℕ) ≠ 0)]
  have hp2 : p ∈ (m ^ 2).primeFactors := by
    rw [hprimeFactors_eq]; exact hp
  have hq2 : q ∈ (m ^ 2).primeFactors := by
    rw [hprimeFactors_eq]; exact hq
  have hfacpow : ∀ r ∈ (m ^ 2).primeFactors,
      (m ^ 2).factorization r = 2 * m.factorization r := by
    intro r hr
    rw [Nat.factorization_pow]
    simp
  have htot := Nat.totient_eq_prod_factorization hm2
  rw [Nat.prod_factorization_eq_prod_primeFactors] at htot
  rw [htot]
  let f : ℕ → ℕ := fun r =>
    r ^ ((m ^ 2).factorization r - 1) * (r - 1)
  have hfactor_p : p ^ (2 * m.factorization p - 1) ∣ f p := by
    dsimp [f]
    rw [hfacpow p hp2]
    exact dvd_mul_of_dvd_left (by rfl) (p - 1)
  have hfactor_q : p ∣ f q := by
    dsimp [f]
    exact dvd_mul_of_dvd_right hdiv _
  have hprod_pq : p ^ (2 * m.factorization p) ∣ f p * f q := by
    have hmul : p ^ (2 * m.factorization p - 1) * p ∣ f p * f q :=
      mul_dvd_mul hfactor_p hfactor_q
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpos := hprime.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hp)
    have hpow : p ^ (2 * m.factorization p) =
        p ^ (2 * m.factorization p - 1) * p := by
      have hpos' : 1 ≤ m.factorization p := hpos
      have hk : 2 * m.factorization p = (2 * m.factorization p - 1) + 1 := by omega
      have h1 : p ^ (2 * m.factorization p) =
          p ^ ((2 * m.factorization p - 1) + 1) :=
        congrArg (fun k => p ^ k) hk
      exact h1.trans (pow_succ p (2 * m.factorization p - 1))
    rwa [hpow]
  have hpq_subset : ({p, q} : Finset ℕ) ⊆ (m ^ 2).primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp2
    · exact hq2
  have hprod_pair : f p * f q = ∏ r ∈ ({p, q} : Finset ℕ), f r := by
    rw [Finset.prod_pair hqp.symm]
  have hsubset_dvd : (∏ r ∈ ({p, q} : Finset ℕ), f r) ∣
      ∏ r ∈ (m ^ 2).primeFactors, f r :=
    Finset.prod_dvd_prod_of_subset ({p, q} : Finset ℕ) (m ^ 2).primeFactors f hpq_subset
  rw [← hprod_pair] at hsubset_dvd
  exact dvd_trans hprod_pq hsubset_dvd

/-- Strengthened vertex demand: for any solution, the incoming p-adic supply at `p`
is at least `2 v_p(m) - 1`. -/
theorem strong_vertex_demand_of_solution {m p : ℕ}
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (hp : p ∈ m.primeFactors) :
    2 * m.factorization p ≤ weightedInSum m p + 1 := by
  classical
  have hm0 : m ≠ 0 := by
    intro h
    subst h
    simp at hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hsig0 : sigma 1 (m ^ 2) ≠ 0 := by
    exact (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero 2 hm0)).ne'
  have hdvd := pow_two_mul_factorization_sub_one_dvd_sigma_sq hm0 hp heq
  have hle_fac : 2 * m.factorization p - 1 ≤ (sigma 1 (m ^ 2)).factorization p :=
    (hprime.pow_dvd_iff_le_factorization hsig0).mp hdvd
  rw [factorization_sigma_sq_eq_sum_edgeVal hm0 hprime] at hle_fac
  have hpos := hprime.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hp)
  have hfac_ge_one : 1 ≤ m.factorization p := hpos
  have hsum : ∑ q ∈ m.primeFactors, edgeVal m q p = weightedInSum m p := by
    rfl
  rw [hsum] at hle_fac
  omega

/-- If another support prime `q ≠ p` satisfies `q ≡ 1 (mod p)`, the demand at `p`
is at least `2 v_p(m)` (one full extra unit compared with the generic bound). -/
theorem two_mul_factorization_le_weightedInSum_of_dvd_sub_one {m p q : ℕ}
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (hp : p ∈ m.primeFactors) (hq : q ∈ m.primeFactors) (hqp : q ≠ p)
    (hdiv : p ∣ q - 1) :
    2 * m.factorization p ≤ weightedInSum m p := by
  classical
  have hm0 : m ≠ 0 := by
    intro h
    subst h
    simp at hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hsig0 : sigma 1 (m ^ 2) ≠ 0 := by
    exact (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero 2 hm0)).ne'
  have hphi := pow_two_mul_factorization_dvd_totient_sq_of_dvd_sub_one hm0 hp hq hqp hdiv
  have hphi_sig : p ^ (2 * m.factorization p) ∣ sigma 1 (m ^ 2) := by
    rw [heq]
    exact dvd_add (by
      rw [hprime.pow_dvd_iff_le_factorization (pow_ne_zero 2 hm0)]
      rw [Nat.factorization_pow]
      simp) hphi
  have hle_fac : 2 * m.factorization p ≤ (sigma 1 (m ^ 2)).factorization p :=
    (hprime.pow_dvd_iff_le_factorization hsig0).mp hphi_sig
  rw [factorization_sigma_sq_eq_sum_edgeVal hm0 hprime] at hle_fac
  simpa [weightedInSum] using hle_fac

end A228947
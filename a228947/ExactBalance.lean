import RatioIdentity
import StrongDemand
import ThreeMod

open ArithmeticFunction

namespace A228947

/-- The squarefree product of the prime support, \(P=\prod_{p\mid m}p\). -/
def supportP (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, p

/-- The Euler product numerator, \(\Phi=\prod_{p\mid m}(p-1)\). -/
def supportPhi (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, (p - 1)

/-- The square part remaining after removing one copy of each support prime,
\(N=\prod_{p\mid m}p^{2v_p(m)-1}\), so \(P N=m^2\). -/
def reducedM (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, p ^ (2 * m.factorization p - 1)

lemma supportP_ne_zero (m : ℕ) : supportP m ≠ 0 := by
  unfold supportP
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact (Nat.prime_of_mem_primeFactors hp).ne_zero

lemma supportPhi_pos (m : ℕ) : 0 < supportPhi m := by
  unfold supportPhi
  refine Finset.prod_pos (fun p hp => ?_)
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  omega

lemma supportP_positive (m : ℕ) : 0 < supportP m :=
  Nat.pos_of_ne_zero (supportP_ne_zero m)

lemma reducedM_ne_zero {m : ℕ} (hm0 : m ≠ 0) : reducedM m ≠ 0 := by
  unfold reducedM
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

lemma supportP_mul_reducedM {m : ℕ} (hm0 : m ≠ 0) :
    supportP m * reducedM m = m ^ 2 := by
  unfold supportP reducedM
  rw [← Finset.prod_mul_distrib]
  calc
    (∏ p ∈ m.primeFactors, p * p ^ (2 * m.factorization p - 1))
        = ∏ p ∈ m.primeFactors, p ^ (2 * m.factorization p) := by
          refine Finset.prod_congr rfl (fun p hp => ?_)
          have hpPrime := Nat.prime_of_mem_primeFactors hp
          have hpos := hpPrime.factorization_pos_of_dvd hm0
            (Nat.dvd_of_mem_primeFactors hp)
          have hpos' : 1 ≤ m.factorization p := hpos
          calc
            p * p ^ (2 * m.factorization p - 1)
                = p ^ 1 * p ^ (2 * m.factorization p - 1) := by rw [pow_one]
            _ = p ^ (1 + (2 * m.factorization p - 1)) := by rw [← pow_add]
            _ = p ^ (2 * m.factorization p) := by
                  congr 1
                  omega
    _ = m ^ 2 := (sq_eq_prod_prime_factorization hm0).symm

lemma ratioX_eq_supportPhi_div_supportP (m : ℕ) :
    ratioX m = (supportPhi m : ℚ) / (supportP m : ℚ) := by
  classical
  unfold ratioX supportPhi supportP
  push_cast
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have hpPrime := Nat.prime_of_mem_primeFactors hp
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hpPrime.ne_zero
  have hp1 : 1 ≤ p := hpPrime.one_le
  rw [Nat.cast_sub hp1]
  norm_num
  field_simp [hpQ]

/-- Exact integer form of the solution equation:
\(\sigma(m^2)=N(P+\Phi)\), where \(N=m^2/P=\prod p^{2a_p-1}\). -/
lemma solution_sigma_eq_reducedM_mul_support {m : ℕ} (hm0 : m ≠ 0)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    sigma 1 (m ^ 2) = reducedM m * (supportP m + supportPhi m) := by
  classical
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hmQ : ((m ^ 2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hm2
  have hPne : (supportP m : ℚ) ≠ 0 := by
    exact_mod_cast supportP_ne_zero m
  have hL := (equation_iff_ratioL_eq_one_add_ratioX hm0).mp heq
  have hsig := sigma_ratio_eq_ratioL hm0
  have hratioX := ratioX_eq_supportPhi_div_supportP m
  have hrat : (sigma 1 (m ^ 2) : ℚ) / ((m ^ 2 : ℕ) : ℚ) =
      ((supportP m : ℚ) + (supportPhi m : ℚ)) / (supportP m : ℚ) := by
    rw [hsig, hL, hratioX]
    field_simp [hPne]
  have hcross := (div_eq_div_iff hmQ hPne).mp hrat
  have hPN : ((m ^ 2 : ℕ) : ℚ) =
      (supportP m : ℚ) * (reducedM m : ℚ) := by
    have hnat : supportP m * reducedM m = m ^ 2 := supportP_mul_reducedM hm0
    exact_mod_cast hnat.symm
  rw [hPN] at hcross
  have hcross' : (sigma 1 (m ^ 2) : ℚ) * (supportP m : ℚ) =
      ((supportP m : ℚ) + (supportPhi m : ℚ)) * (reducedM m : ℚ) *
        (supportP m : ℚ) := by
    rw [hcross]
    ring
  have hQ : (sigma 1 (m ^ 2) : ℚ) =
      ((supportP m : ℚ) + (supportPhi m : ℚ)) * (reducedM m : ℚ) :=
    mul_right_cancel₀ hPne hcross'
  have hQ' : (sigma 1 (m ^ 2) : ℚ) =
      (reducedM m : ℚ) * ((supportP m : ℚ) + (supportPhi m : ℚ)) := by
    rw [hQ]
    ring
  exact_mod_cast hQ'

lemma reducedM_factorization {m p : ℕ} (hm0 : m ≠ 0)
    (hp : p ∈ m.primeFactors) :
    (reducedM m).factorization p = 2 * m.factorization p - 1 := by
  classical
  unfold reducedM
  have hnonzero : ∀ q ∈ m.primeFactors,
      q ^ (2 * m.factorization q - 1) ≠ 0 := by
    intro q hq
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero
  rw [Nat.factorization_prod_apply hnonzero]
  rw [Finset.sum_eq_single p]
  · exact Nat.factorization_pow_self (Nat.prime_of_mem_primeFactors hp)
  · intro q hq hqp
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdvd
    have hpPrime := Nat.prime_of_mem_primeFactors hp
    have hqPrime := Nat.prime_of_mem_primeFactors hq
    have hpq : p ∣ q := by
      exact (hpPrime.dvd_of_dvd_pow hdvd)
    exact hqp ((Nat.prime_dvd_prime_iff_eq hpPrime hqPrime).mp hpq).symm
  · intro hnot
    exact absurd hp hnot

lemma supportP_add_supportPhi_ne_zero (m : ℕ) :
    supportP m + supportPhi m ≠ 0 := by
  have hP : 0 < supportP m := supportP_positive m
  have hPhi : 0 < supportPhi m := supportPhi_pos m
  omega

/-- Exact vertex balance: the total incoming supply at `p` equals
\(2v_p(m)-1+v_p(P+\Phi)\). -/
theorem weightedInSum_eq_exact_of_solution {m p : ℕ} (hm0 : m ≠ 0)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (hp : p ∈ m.primeFactors) :
    weightedInSum m p =
      2 * m.factorization p - 1 +
        (supportP m + supportPhi m).factorization p := by
  classical
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hval : weightedInSum m p = (sigma 1 (m ^ 2)).factorization p := by
    rw [factorization_sigma_sq_eq_sum_edgeVal hm0 hpprime]
    rfl
  have hsig := solution_sigma_eq_reducedM_mul_support hm0 heq
  have hN := reducedM_ne_zero hm0
  have hSum := supportP_add_supportPhi_ne_zero m
  rw [hval, hsig, Nat.factorization_mul hN hSum]
  rw [Finsupp.add_apply, reducedM_factorization hm0 hp]

/-- Support primes congruent to `1` modulo `3`. -/
def mod3OnePrimes (m : ℕ) : Finset ℕ :=
  m.primeFactors.filter (fun q => q % 3 = 1)

lemma supportP_three_dvd {m : ℕ} (h3 : 3 ∈ m.primeFactors) :
    3 ∣ supportP m := by
  unfold supportP
  simpa using Finset.dvd_prod_of_mem (fun p => p) h3

lemma supportP_factorization_of_mem {m p : ℕ} (hp : p ∈ m.primeFactors) :
    (supportP m).factorization p = 1 := by
  classical
  unfold supportP
  have hnonzero : ∀ q ∈ m.primeFactors, q ≠ 0 := by
    intro q hq
    exact (Nat.prime_of_mem_primeFactors hq).ne_zero
  rw [Nat.factorization_prod_apply hnonzero]
  rw [Finset.sum_eq_single p]
  · rw [(Nat.prime_of_mem_primeFactors hp).factorization_self]
  · intro q hq hqne
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hdvd
    have hpPrime := Nat.prime_of_mem_primeFactors hp
    have hqPrime := Nat.prime_of_mem_primeFactors hq
    have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hpPrime hqPrime).mp hdvd
    exact hqne hpq.symm
  · intro hnot
    exact absurd hp hnot

lemma supportP_factorization_three {m : ℕ} (h3 : 3 ∈ m.primeFactors) :
    (supportP m).factorization 3 = 1 := by
  exact supportP_factorization_of_mem h3

/-- If a support prime already occurs to order at least two in `supportPhi`, then
its exact order in `supportP + supportPhi` is forced to be exactly one. -/
lemma supportSum_factorization_eq_one_of_two_le_supportPhi {m p : ℕ}
    (hp : p ∈ m.primeFactors)
    (hPhi : 2 ≤ (supportPhi m).factorization p) :
    (supportP m + supportPhi m).factorization p = 1 := by
  classical
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hPfac : (supportP m).factorization p = 1 :=
    supportP_factorization_of_mem hp
  have hPne : supportP m ≠ 0 := supportP_ne_zero m
  have hPhine : supportPhi m ≠ 0 := (supportPhi_pos m).ne'
  have hNne : supportP m + supportPhi m ≠ 0 := supportP_add_supportPhi_ne_zero m
  have hPdiv : p ∣ supportP m := by
    simpa using (hpPrime.pow_dvd_iff_le_factorization (k := 1) hPne).mpr
      (by omega)
  have hP2not : ¬ p ^ 2 ∣ supportP m := by
    intro h2
    have hle : 2 ≤ (supportP m).factorization p :=
      (hpPrime.pow_dvd_iff_le_factorization (k := 2) hPne).mp h2
    omega
  have hPhi2 : p ^ 2 ∣ supportPhi m :=
    (hpPrime.pow_dvd_iff_le_factorization (k := 2) hPhine).mpr hPhi
  have hSumDiv : p ∣ supportP m + supportPhi m :=
    dvd_add hPdiv (dvd_trans (by norm_num : p ∣ p ^ 2) hPhi2)
  have hSumNot2 : ¬ p ^ 2 ∣ supportP m + supportPhi m := by
    intro hS
    have hsub : p ^ 2 ∣ (supportP m + supportPhi m) - supportPhi m :=
      Nat.dvd_sub hS hPhi2
    have hsubEq : (supportP m + supportPhi m) - supportPhi m = supportP m :=
      Nat.add_sub_cancel_right (supportP m) (supportPhi m)
    rw [hsubEq] at hsub
    exact hP2not hsub
  have hge1 : 1 ≤ (supportP m + supportPhi m).factorization p := by
    exact (hpPrime.pow_dvd_iff_le_factorization (k := 1) hNne).mp
      (by simpa using hSumDiv)
  have hlt2 : ¬ 2 ≤ (supportP m + supportPhi m).factorization p := by
    intro h2
    have hd : p ^ 2 ∣ supportP m + supportPhi m :=
      (hpPrime.pow_dvd_iff_le_factorization (k := 2) hNne).mpr h2
    exact hSumNot2 hd
  omega

lemma supportP_not_nine_dvd {m : ℕ} (h3 : 3 ∈ m.primeFactors) :
    ¬ 9 ∣ supportP m := by
  intro h9
  have hfac := supportP_factorization_three h3
  have hp3 : Nat.Prime 3 := by norm_num
  have hle : 2 ≤ (supportP m).factorization 3 := by
    exact (hp3.pow_dvd_iff_le_factorization (supportP_ne_zero m)).mp
      (by simpa using h9)
  rw [hfac] at hle
  omega

lemma supportPhi_nine_dvd {m : ℕ} (hcard : 2 ≤ (mod3OnePrimes m).card) :
    9 ∣ supportPhi m := by
  classical
  unfold supportPhi mod3OnePrimes at *
  have hcard1 : 1 < (m.primeFactors.filter (fun q => q % 3 = 1)).card := by
    omega
  obtain ⟨q1, hq1, q2, hq2, hqne⟩ := Finset.one_lt_card.mp hcard1
  have hq1S : q1 ∈ m.primeFactors := (Finset.mem_filter.mp hq1).1
  have hq2S : q2 ∈ m.primeFactors := (Finset.mem_filter.mp hq2).1
  have hq1mod : q1 % 3 = 1 := (Finset.mem_filter.mp hq1).2
  have hq2mod : q2 % 3 = 1 := (Finset.mem_filter.mp hq2).2
  have hq1pos : 0 < q1 := (Nat.prime_of_mem_primeFactors hq1S).pos
  have hq2pos : 0 < q2 := (Nat.prime_of_mem_primeFactors hq2S).pos
  have hdiv1 : 3 ∣ q1 - 1 := (dvd_sub_one_iff_mod_eq_one_three hq1pos).mpr hq1mod
  have hdiv2 : 3 ∣ q2 - 1 := (dvd_sub_one_iff_mod_eq_one_three hq2pos).mpr hq2mod
  have hpair9 : 9 ∣ (q1 - 1) * (q2 - 1) := by
    simpa [pow_two] using mul_dvd_mul hdiv1 hdiv2
  have hpairdvd : (q1 - 1) * (q2 - 1) ∣ supportPhi m := by
    rw [show supportPhi m =
        ∏ p ∈ m.primeFactors, (p - 1) by rfl]
    have hsubset : ({q1, q2} : Finset ℕ) ⊆ m.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hq1S
      · exact hq2S
    have hd := Finset.prod_dvd_prod_of_subset ({q1, q2} : Finset ℕ)
      m.primeFactors (fun p => p - 1) hsubset
    simpa [Finset.prod_pair hqne] using hd
  exact dvd_trans hpair9 hpairdvd

lemma supportSum_factorization_three_eq_one {m : ℕ}
    (h3 : 3 ∈ m.primeFactors) (hcard : 2 ≤ (mod3OnePrimes m).card) :
    (supportP m + supportPhi m).factorization 3 = 1 := by
  have hP3 : 3 ∣ supportP m := supportP_three_dvd h3
  have hPhi9 : 9 ∣ supportPhi m := supportPhi_nine_dvd hcard
  have hPhi3 : 3 ∣ supportPhi m := dvd_trans (by norm_num : 3 ∣ 9) hPhi9
  have hNpos : 0 < supportP m + supportPhi m := by
    have hP := supportP_positive m
    have hPhi := supportPhi_pos m
    omega
  have hNne : supportP m + supportPhi m ≠ 0 := Nat.ne_of_gt hNpos
  have h3N : 3 ∣ supportP m + supportPhi m := dvd_add hP3 hPhi3
  have hnot9 : ¬ 9 ∣ supportP m + supportPhi m := by
    intro h9
    have hdiff : 9 ∣ (supportP m + supportPhi m) - supportPhi m :=
      Nat.dvd_sub h9 hPhi9
    have hsub : (supportP m + supportPhi m) - supportPhi m = supportP m :=
      Nat.add_sub_cancel_right (supportP m) (supportPhi m)
    rw [hsub] at hdiff
    exact supportP_not_nine_dvd h3 hdiff
  have hp3 : Nat.Prime 3 := by norm_num
  have hge1 : 1 ≤ (supportP m + supportPhi m).factorization 3 := by
    exact (hp3.pow_dvd_iff_le_factorization (k := 1) hNne).mp
      (by simpa using h3N)
  have hnot2 : ¬ 2 ≤ (supportP m + supportPhi m).factorization 3 := by
    intro h2
    have hd : 3 ^ 2 ∣ supportP m + supportPhi m :=
      (hp3.pow_dvd_iff_le_factorization (k := 2) hNne).mpr h2
    exact hnot9 (by simpa using hd)
  omega

lemma edgeVal_three_eq_zero_of_not_mod_one {m q : ℕ}
    (hq : q ∈ m.primeFactors) (hmod : q % 3 ≠ 1) :
    edgeVal m q 3 = 0 := by
  have hqPrime := Nat.prime_of_mem_primeFactors hq
  have hnot : ¬ 3 ∣ sigma 1 (q ^ (2 * m.factorization q)) := by
    intro hd
    have hcond := (three_dvd_sigma_prime_pow (p := q) (e := m.factorization q) hqPrime).mp hd
    exact hmod hcond.1
  unfold edgeVal
  exact padicValNat.eq_zero_of_not_dvd hnot

lemma edgeVal_three_eq_of_mod_one {m q : ℕ}
    (hq : q ∈ m.primeFactors) (hmod : q % 3 = 1) :
    edgeVal m q 3 = padicValNat 3 (2 * m.factorization q + 1) := by
  have hqPrime := Nat.prime_of_mem_primeFactors hq
  have hqpos : 0 < q := hqPrime.pos
  have hne : 3 ≠ q := by
    intro h
    subst q
    norm_num at hmod
  have hdiv : 3 ∣ q - 1 := (dvd_sub_one_iff_mod_eq_one_three hqpos).mpr hmod
  unfold edgeVal
  exact padicValNat_sigma_prime_pow_of_dvd_sub_one
    (p := 3) (q := q) (a := m.factorization q)
    (by norm_num : Nat.Prime 3) hqPrime hne (by norm_num) hdiv

lemma weightedInSum_three_eq_sum_mod3 (m : ℕ) :
    weightedInSum m 3 =
      ∑ q ∈ mod3OnePrimes m, padicValNat 3 (2 * m.factorization q + 1) := by
  classical
  have hpoint : ∀ q ∈ m.primeFactors, edgeVal m q 3 =
      if q % 3 = 1 then padicValNat 3 (2 * m.factorization q + 1) else 0 := by
    intro q hq
    split_ifs with hmod
    · exact edgeVal_three_eq_of_mod_one hq hmod
    · exact edgeVal_three_eq_zero_of_not_mod_one hq hmod
  calc
    weightedInSum m 3 = ∑ q ∈ m.primeFactors, edgeVal m q 3 := rfl
    _ = ∑ q ∈ m.primeFactors,
          (if q % 3 = 1 then padicValNat 3 (2 * m.factorization q + 1) else 0) :=
        Finset.sum_congr rfl hpoint
    _ = ∑ q ∈ mod3OnePrimes m, padicValNat 3 (2 * m.factorization q + 1) := by
        unfold mod3OnePrimes
        rw [← Finset.sum_filter]

/-- Exact modulo-3 balance when at least two support primes are `1 mod 3`. -/
theorem mod3_balance_of_solution {m : ℕ} (hm0 : m ≠ 0)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (h3 : 3 ∈ m.primeFactors) (hcard : 2 ≤ (mod3OnePrimes m).card) :
    ∑ q ∈ mod3OnePrimes m, padicValNat 3 (2 * m.factorization q + 1) =
      2 * m.factorization 3 := by
  have hexact := weightedInSum_eq_exact_of_solution hm0 heq h3
  have hr := supportSum_factorization_three_eq_one h3 hcard
  have hw := weightedInSum_three_eq_sum_mod3 m
  have h3prime := Nat.prime_of_mem_primeFactors h3
  have ha3pos : 1 ≤ m.factorization 3 :=
    h3prime.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors h3)
  rw [hw, hr] at hexact
  omega

lemma mod3_one_of_squarefree_support {m p : ℕ} (hm0 : m ≠ 0) (hodd : Odd m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (hsqfree : ∀ q ∈ m.primeFactors, m.factorization q = 1)
    (hp : p ∈ m.primeFactors) (hp3 : p ≠ 3) :
    p % 3 = 1 := by
  classical
  obtain ⟨q, hqS, hqp, hedge⟩ := exists_in_ne_of_solution hodd heq hp
  have hpPrime := Nat.prime_of_mem_primeFactors hp
  have hqPrime := Nat.prime_of_mem_primeFactors hqS
  have hne : p ≠ q := hqp.symm
  have hqfac : m.factorization q = 1 := hsqfree q hqS
  have hcrit := (primeEdge_iff_order_dvd_or_dvd_sub_one hpPrime hqPrime hne).mp hedge
  rcases hcrit with ⟨hdiv_pq, hp3dvd⟩ | ⟨hnotdiv, hdvd⟩
  · have hp_eq3 : p = 3 :=
      (Nat.prime_dvd_prime_iff_eq hpPrime (by norm_num : Nat.Prime 3)).mp
        (by simpa [hqfac] using hp3dvd)
    exact absurd hp_eq3 hp3
  · have hcon := primeEdge_order_constraints_of_not_dvd_sub_one hpPrime hqPrime hne
      hnotdiv hedge
    dsimp only at hcon
    rcases hcon with ⟨hdpos, hdge3, hdodd, hdvd_pm1, hdvdn, hpd⟩
    rw [hqfac] at hdvdn
    have hdvd3 : primeOrder p q ∣ 3 := by simpa using hdvdn
    have hle3 : primeOrder p q ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd3
    have hd_eq3 : primeOrder p q = 3 := by omega
    have h3dvd_pm1 : 3 ∣ p - 1 := by
      rw [← hd_eq3]
      exact hdvd_pm1
    exact (dvd_sub_one_iff_mod_eq_one_three hpPrime.pos).mp h3dvd_pm1

lemma mod3OnePrimes_eq_erase_of_squarefree {m : ℕ} (hm0 : m ≠ 0) (hodd : Odd m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (hsqfree : ∀ q ∈ m.primeFactors, m.factorization q = 1)
    (h3 : 3 ∈ m.primeFactors) :
    mod3OnePrimes m = m.primeFactors.erase 3 := by
  ext q
  constructor
  · intro hq
    have hqS : q ∈ m.primeFactors := (Finset.mem_filter.mp hq).1
    have hqmod : q % 3 = 1 := (Finset.mem_filter.mp hq).2
    have hqne : q ≠ 3 := by
      intro h
      subst q
      norm_num at hqmod
    exact Finset.mem_erase.mpr ⟨hqne, hqS⟩
  · intro hq
    have hqne : q ≠ 3 := (Finset.mem_erase.mp hq).1
    have hqS : q ∈ m.primeFactors := (Finset.mem_erase.mp hq).2
    have hqmod : q % 3 = 1 :=
      mod3_one_of_squarefree_support hm0 hodd heq hsqfree hqS hqne
    exact Finset.mem_filter.mpr ⟨hqS, hqmod⟩

/-- Non-squarefree propagation: an edge into a support prime `p ≡ 2 (mod 3)` must
come from a source whose exponent is at least `2`. -/
theorem source_factorization_ge_two_of_mod_two_target {m p q : ℕ} (hm0 : m ≠ 0)
    (hp : p ∈ m.primeFactors) (hq : q ∈ m.primeFactors) (hqp : q ≠ p)
    (hedge : primeEdge m q p) (hpmod : p % 3 = 2) :
    2 ≤ m.factorization q := by
  classical
  have hpPrime := Nat.prime_of_mem_primeFactors hp
  have hqPrime := Nat.prime_of_mem_primeFactors hq
  have hqpos : 1 ≤ m.factorization q :=
    hqPrime.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hq)
  by_contra hnot
  have hqfac : m.factorization q = 1 := by omega
  have hp_ne3 : p ≠ 3 := by
    intro h
    subst p
    norm_num at hpmod
  have hcrit := (primeEdge_iff_order_dvd_or_dvd_sub_one hpPrime hqPrime hqp.symm).mp hedge
  rcases hcrit with ⟨hdiv_pq, hp3dvd⟩ | ⟨hnotdiv, hdvd⟩
  · have hp_eq3 : p = 3 :=
      (Nat.prime_dvd_prime_iff_eq hpPrime (by norm_num : Nat.Prime 3)).mp
        (by simpa [hqfac] using hp3dvd)
    exact hp_ne3 hp_eq3
  · have hcon := primeEdge_order_constraints_of_not_dvd_sub_one hpPrime hqPrime
      hqp.symm hnotdiv hedge
    dsimp only at hcon
    rcases hcon with ⟨hdpos, hdge3, hdodd, hdvd_pm1, hdvdn, hpd⟩
    rw [hqfac] at hdvdn
    have hdvd3 : primeOrder p q ∣ 3 := by simpa using hdvdn
    have hle3 : primeOrder p q ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd3
    have hd_eq3 : primeOrder p q = 3 := by omega
    have h3dvd_pm1 : 3 ∣ p - 1 := by
      rw [← hd_eq3]
      exact hdvd_pm1
    have hpmod1 : p % 3 = 1 :=
      (dvd_sub_one_iff_mod_eq_one_three hpPrime.pos).mp h3dvd_pm1
    omega

/-- A squarefree source edge with target different from `3` must land on a prime
congruent to `1` modulo `3`. -/
theorem target_mod3_one_of_source_squarefree_edge {m p q : ℕ}
    (hp : p ∈ m.primeFactors) (hq : q ∈ m.primeFactors) (hqp : q ≠ p)
    (hedge : primeEdge m q p) (hqfac : m.factorization q = 1) (hp3 : p ≠ 3) :
    p % 3 = 1 := by
  classical
  have hpPrime := Nat.prime_of_mem_primeFactors hp
  have hqPrime := Nat.prime_of_mem_primeFactors hq
  have hcrit := (primeEdge_iff_order_dvd_or_dvd_sub_one hpPrime hqPrime hqp.symm).mp hedge
  rcases hcrit with ⟨hdiv_pq, hp3dvd⟩ | ⟨hnotdiv, hdvd⟩
  · have hp_eq3 : p = 3 :=
      (Nat.prime_dvd_prime_iff_eq hpPrime (by norm_num : Nat.Prime 3)).mp
        (by simpa [hqfac] using hp3dvd)
    exact absurd hp_eq3 hp3
  · have hcon := primeEdge_order_constraints_of_not_dvd_sub_one hpPrime hqPrime
      hqp.symm hnotdiv hedge
    dsimp only at hcon
    rcases hcon with ⟨hdpos, hdge3, hdodd, hdvd_pm1, hdvdn, hpd⟩
    rw [hqfac] at hdvdn
    have hdvd3 : primeOrder p q ∣ 3 := by simpa using hdvdn
    have hle3 : primeOrder p q ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd3
    have hd_eq3 : primeOrder p q = 3 := by omega
    have h3dvd_pm1 : 3 ∣ p - 1 := by
      rw [← hd_eq3]
      exact hdvd_pm1
    exact (dvd_sub_one_iff_mod_eq_one_three hpPrime.pos).mp h3dvd_pm1

/-- A squarefree solution with `3 | m` and at least four prime factors is impossible:
this is the formal squarefree part of the `H5b` exclusion. -/
theorem squarefree_H5b_excluded {m : ℕ} (hm0 : m ≠ 0) (hodd : Odd m)
    (hω : 4 ≤ m.primeFactors.card)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (hsqfree : ∀ q ∈ m.primeFactors, m.factorization q = 1)
    (h3 : 3 ∈ m.primeFactors) : False := by
  classical
  have hS1eq := mod3OnePrimes_eq_erase_of_squarefree hm0 hodd heq hsqfree h3
  have hcardS1 : (mod3OnePrimes m).card = m.primeFactors.card - 1 := by
    rw [hS1eq, Finset.card_erase_of_mem h3]
  have hcard : 2 ≤ (mod3OnePrimes m).card := by
    omega
  have hbal := mod3_balance_of_solution hm0 heq h3 hcard
  have hsum_card :
      ∑ q ∈ mod3OnePrimes m, padicValNat 3 (2 * m.factorization q + 1) =
        (mod3OnePrimes m).card := by
    calc
      ∑ q ∈ mod3OnePrimes m, padicValNat 3 (2 * m.factorization q + 1)
          = ∑ q ∈ mod3OnePrimes m, 1 := by
            refine Finset.sum_congr rfl (fun q hq => ?_)
            have hqS : q ∈ m.primeFactors := (Finset.mem_filter.mp hq).1
            have hqfac := hsqfree q hqS
            rw [hqfac]
            haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
            norm_num only [Nat.mul_one, Nat.reduceAdd]
            exact padicValNat_self
      _ = (mod3OnePrimes m).card := by simp
  have h3fac := hsqfree 3 h3
  rw [hsum_card, h3fac] at hbal
  omega

lemma primeEdge_ne_self_of_prime {m q : ℕ} (hq : q.Prime)
    (h : primeEdge m q q) : False := by
  exact not_dvd_sigma_prime_pow_self (p := q) (a := m.factorization q) hq h

/-- Along any directed walk in the support graph: a step into a `2 mod 3` target
must have non-squarefree source, and a squarefree step to a target different from
`3` must land in a `1 mod 3` prime. -/
theorem walk_mod3_constraints {m k : ℕ} {v : ℕ → ℕ}
    (hm0 : m ≠ 0) (hvmem : ∀ i ≤ k, v i ∈ m.primeFactors)
    (hvedge : ∀ i < k, primeEdge m (v i) (v (i + 1))) :
    (∀ i < k, v (i + 1) % 3 = 2 → 2 ≤ m.factorization (v i)) ∧
      (∀ i < k, v (i + 1) ≠ 3 → m.factorization (v i) = 1 →
        v (i + 1) % 3 = 1) := by
  constructor
  · intro i hi hmod
    have hp : v (i + 1) ∈ m.primeFactors := hvmem (i + 1) (by omega)
    have hq : v i ∈ m.primeFactors := hvmem i (by omega)
    have hpPrime := Nat.prime_of_mem_primeFactors hp
    have hne : v i ≠ v (i + 1) := by
      intro heq
      have hself : primeEdge m (v (i + 1)) (v (i + 1)) := by
        simpa only [heq] using hvedge i hi
      exact primeEdge_ne_self_of_prime hpPrime hself
    exact source_factorization_ge_two_of_mod_two_target hm0 hp hq hne
      (hvedge i hi) hmod
  · intro i hi hpne hqfac
    have hp : v (i + 1) ∈ m.primeFactors := hvmem (i + 1) (by omega)
    have hq : v i ∈ m.primeFactors := hvmem i (by omega)
    have hpPrime := Nat.prime_of_mem_primeFactors hp
    have hne : v i ≠ v (i + 1) := by
      intro heq
      have hself : primeEdge m (v (i + 1)) (v (i + 1)) := by
        simpa only [heq] using hvedge i hi
      exact primeEdge_ne_self_of_prime hpPrime hself
    exact target_mod3_one_of_source_squarefree_edge hp hq hne
      (hvedge i hi) hqfac hpne

/-- If there is a unique support prime `q ≡ 1 (mod 3)`, its 3-adic edge weight
into `3` must cover the full demand at `3`. -/
theorem unique_mod3_source_weight_ge_two_mul_factorization {m q : ℕ}
    (hm0 : m ≠ 0)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (h3 : 3 ∈ m.primeFactors) (huniq : mod3OnePrimes m = {q}) :
    2 * m.factorization 3 ≤ padicValNat 3 (2 * m.factorization q + 1) := by
  classical
  have hqmem : q ∈ mod3OnePrimes m := by
    rw [huniq]
    simp
  have hqS : q ∈ m.primeFactors := (Finset.mem_filter.mp hqmem).1
  have hqmod : q % 3 = 1 := (Finset.mem_filter.mp hqmem).2
  have hqPrime := Nat.prime_of_mem_primeFactors hqS
  have hqp : q ≠ 3 := by
    intro h
    subst q
    norm_num at hqmod
  have hdiv : 3 ∣ q - 1 := (dvd_sub_one_iff_mod_eq_one_three hqPrime.pos).mpr hqmod
  have hstrong := two_mul_factorization_le_weightedInSum_of_dvd_sub_one
    heq h3 hqS hqp hdiv
  have hsum := weightedInSum_three_eq_sum_mod3 m
  rw [hsum, huniq] at hstrong
  simpa using hstrong

theorem unique_mod3_source_pow_le {m q : ℕ}
    (hm0 : m ≠ 0)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (h3 : 3 ∈ m.primeFactors) (huniq : mod3OnePrimes m = {q}) :
    3 ^ (2 * m.factorization 3) ≤ 2 * m.factorization q + 1 := by
  have hle := unique_mod3_source_weight_ge_two_mul_factorization hm0 heq h3 huniq
  have hnonzero : 2 * m.factorization q + 1 ≠ 0 := by omega
  have hdvd : 3 ^ (2 * m.factorization 3) ∣ 2 * m.factorization q + 1 :=
    (padicValNat_dvd_iff_le (p := 3) (a := 2 * m.factorization q + 1)
      (n := 2 * m.factorization 3) hnonzero).mpr hle
  exact Nat.le_of_dvd (by omega) hdvd

/-- If `R` is a largest prime in the support, then `R` does not divide
`P + Φ`. Indeed, modulo `R`, `P` vanishes and `Φ ≡ -∏_{p≠R}(p-1)`, and each
factor `p-1` is a nonzero integer strictly smaller than `R`. -/
theorem largest_prime_not_dvd_support_sum {m R : ℕ} (hR : R ∈ m.primeFactors)
    (hmax : ∀ p ∈ m.primeFactors, p ≤ R) :
    ¬ R ∣ supportP m + supportPhi m := by
  classical
  let S := m.primeFactors
  let P1 := ∏ p ∈ S.erase R, p
  let Phi1 := ∏ p ∈ S.erase R, (p - 1)
  have hRprime := Nat.prime_of_mem_primeFactors hR
  have hP : supportP m = R * P1 := by
    unfold supportP
    simpa [S, P1] using (Finset.mul_prod_erase S (fun x => x) hR).symm
  have hPhi : supportPhi m = (R - 1) * Phi1 := by
    unfold supportPhi
    simpa [S, Phi1] using (Finset.mul_prod_erase S (fun x => x - 1) hR).symm
  have hnotPhi1 : ¬ R ∣ Phi1 := by
    intro hdvd
    have hExists := (hRprime.prime.dvd_finsetProd_iff (S := S.erase R)
      (g := fun p => p - 1)).mp (by simpa [Phi1] using hdvd)
    obtain ⟨p, hpErase, hpdiv⟩ := hExists
    have hpS : p ∈ S := Finset.mem_of_mem_erase hpErase
    have hpR : p ≠ R := (Finset.mem_erase.mp hpErase).1
    have hpPrime := Nat.prime_of_mem_primeFactors (show p ∈ m.primeFactors from hpS)
    have hp2 : 2 ≤ p := hpPrime.two_le
    have hpLt : p < R := lt_of_le_of_ne (hmax p hpS) hpR
    have hpos : 0 < p - 1 := by omega
    have hle : R ≤ p - 1 := Nat.le_of_dvd hpos hpdiv
    omega
  intro hdvd
  have hPmul : R ∣ R * P1 := dvd_mul_right R P1
  have hdvdPhi : R ∣ supportPhi m := by
    have hle : R * P1 ≤ supportP m + supportPhi m := by omega
    have hsub := Nat.dvd_sub hdvd hPmul
    have hsub' : R ∣ (supportP m + supportPhi m) - R * P1 := hsub
    have heqSub : (supportP m + supportPhi m) - R * P1 = supportPhi m := by
      omega
    rwa [heqSub] at hsub'
  rw [hPhi] at hdvdPhi
  have hdvd1 : R ∣ (R - 1) * Phi1 := hdvdPhi
  have hdvdR : R ∣ R * Phi1 := dvd_mul_right R Phi1
  have hsubMul := Nat.dvd_sub hdvdR hdvd1
  have hdiff : R * Phi1 - (R - 1) * Phi1 = Phi1 := by
    have hR1 : 1 ≤ R := hRprime.one_le
    have hR_eq : R = (R - 1) + 1 := (Nat.sub_add_cancel hR1).symm
    have h : R * Phi1 = (R - 1) * Phi1 + Phi1 := by
      calc
        R * Phi1 = ((R - 1) + 1) * Phi1 := by
          conv_lhs => rw [hR_eq]
        _ = (R - 1) * Phi1 + Phi1 := by rw [Nat.add_mul, one_mul]
    omega
  rw [hdiff] at hsubMul
  exact hnotPhi1 hsubMul

/-- Exact balance at a largest support prime has no residue-valuation error term:
`weightedInSum m R = 2 v_R(m) - 1`. -/
theorem weightedInSum_eq_two_mul_factorization_sub_one_of_max {m R : ℕ}
    (hm0 : m ≠ 0)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (hR : R ∈ m.primeFactors)
    (hmax : ∀ p ∈ m.primeFactors, p ≤ R) :
    weightedInSum m R = 2 * m.factorization R - 1 := by
  have hbal := weightedInSum_eq_exact_of_solution hm0 heq hR
  have hnot := largest_prime_not_dvd_support_sum hR hmax
  have hfac0 : (supportP m + supportPhi m).factorization R = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hnot
  omega

/-- A "clean" support prime `p`, meaning no other support prime is `1 mod p`,
also has zero error term in its exact balance. -/
theorem clean_prime_not_dvd_support_sum {m p : ℕ} (hp : p ∈ m.primeFactors)
    (hclean : ∀ q ∈ m.primeFactors, q ≠ p → ¬ p ∣ q - 1) :
    ¬ p ∣ supportP m + supportPhi m := by
  classical
  let S := m.primeFactors
  let P1 := ∏ q ∈ S.erase p, q
  let Phi1 := ∏ q ∈ S.erase p, (q - 1)
  have hpPrime := Nat.prime_of_mem_primeFactors hp
  have hP : supportP m = p * P1 := by
    unfold supportP
    simpa [S, P1] using (Finset.mul_prod_erase S (fun x => x) hp).symm
  have hPhi : supportPhi m = (p - 1) * Phi1 := by
    unfold supportPhi
    simpa [S, Phi1] using (Finset.mul_prod_erase S (fun x => x - 1) hp).symm
  have hnotPhi1 : ¬ p ∣ Phi1 := by
    intro hdvd
    obtain ⟨q, hqErase, hqdiv⟩ :=
      (hpPrime.prime.dvd_finsetProd_iff (S := S.erase p)
        (g := fun r => r - 1)).mp (by simpa [Phi1] using hdvd)
    have hqS : q ∈ S := Finset.mem_of_mem_erase hqErase
    have hqne : q ≠ p := (Finset.mem_erase.mp hqErase).1
    exact hclean q hqS hqne hqdiv
  intro hdvd
  have hPmul : p ∣ p * P1 := dvd_mul_right p P1
  have hle : p * P1 ≤ supportP m + supportPhi m := by omega
  have hdvdPhi : p ∣ supportPhi m := by
    have hsub := Nat.dvd_sub hdvd hPmul
    have hsub' : p ∣ (supportP m + supportPhi m) - p * P1 := hsub
    have heqSub : (supportP m + supportPhi m) - p * P1 = supportPhi m := by
      omega
    rwa [heqSub] at hsub'
  rw [hPhi] at hdvdPhi
  have hnotpm1 : ¬ p ∣ p - 1 := by
    intro hdiv
    have hp2 := hpPrime.two_le
    have hle' := Nat.le_of_dvd (by omega : 0 < p - 1) hdiv
    omega
  rcases hpPrime.prime.dvd_mul.mp hdvdPhi with hdiv | hdiv
  · exact hnotpm1 hdiv
  · exact hnotPhi1 hdiv

/-- Exact balance at a clean support prime has no residue-valuation error term. -/
theorem weightedInSum_eq_two_mul_factorization_sub_one_of_clean {m p : ℕ}
    (hm0 : m ≠ 0)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (hp : p ∈ m.primeFactors)
    (hclean : ∀ q ∈ m.primeFactors, q ≠ p → ¬ p ∣ q - 1) :
    weightedInSum m p = 2 * m.factorization p - 1 := by
  have hbal := weightedInSum_eq_exact_of_solution hm0 heq hp
  have hnot := clean_prime_not_dvd_support_sum hp hclean
  have hfac0 : (supportP m + supportPhi m).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hnot
  omega

/-- Clean/dirty dichotomy for a squarefree support prime: either no other support
prime is `1 mod p` and the incoming weight is exactly `1`, or such a residue
prime exists and the incoming weight is at least `2`. -/
theorem clean_or_dirty_weight_dichotomy {m p : ℕ}
    (hm0 : m ≠ 0)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (hp : p ∈ m.primeFactors) (hfac : m.factorization p = 1) :
    ((∀ q ∈ m.primeFactors, q ≠ p → ¬ p ∣ q - 1) ∧ weightedInSum m p = 1) ∨
      ((∃ q ∈ m.primeFactors, q ≠ p ∧ p ∣ q - 1) ∧
        2 ≤ weightedInSum m p) := by
  classical
  by_cases hclean : ∀ q ∈ m.primeFactors, q ≠ p → ¬ p ∣ q - 1
  · left
    refine ⟨hclean, ?_⟩
    have hw := weightedInSum_eq_two_mul_factorization_sub_one_of_clean hm0 heq hp hclean
    omega
  · right
    have hdirty : ∃ q ∈ m.primeFactors, q ≠ p ∧ p ∣ q - 1 := by
      by_contra hno
      apply hclean
      intro q hq hqp hdiv
      exact hno ⟨q, hq, hqp, hdiv⟩
    rcases hdirty with ⟨q, hqS, hqp, hdiv⟩
    refine ⟨⟨q, hqS, hqp, hdiv⟩, ?_⟩
    have hstrong := two_mul_factorization_le_weightedInSum_of_dvd_sub_one
      heq hp hqS hqp hdiv
    omega

end A228947
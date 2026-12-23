import UniqueMod3

open ArithmeticFunction

namespace A228947

/-- For two distinct roots in `[0,q)` of `x^2+x+1`, their sum is `q-1`. -/
lemma quadratic_roots_sum_eq_pred {q a b : ℕ} (hq : q.Prime)
    (haq : a < q) (hbq : b < q)
    (hqa : q ∣ a ^ 2 + a + 1) (hqb : q ∣ b ^ 2 + b + 1)
    (hab : a ≠ b) : a + b + 1 = q := by
  have hpair : ∀ x y : ℕ, x < y → y < q → q ∣ x ^ 2 + x + 1 →
      q ∣ y ^ 2 + y + 1 → x + y + 1 = q := by
    intro x y hxy hyq hqx hqy
    let d := y - x
    have hdpos : 0 < d := by omega
    have hdlt : d < q := by omega
    have hy_eq : y = x + d := by omega
    have hdiff : y ^ 2 + y + 1 - (x ^ 2 + x + 1) = d * (x + y + 1) := by
      rw [hy_eq]
      have h1 : (x + d) ^ 2 + (x + d) + 1 =
          (x ^ 2 + x + 1) + d * (x + (x + d) + 1) := by ring
      rw [h1]
      simp
    have hdvdDiff : q ∣ d * (x + y + 1) := by
      rw [← hdiff]
      exact Nat.dvd_sub hqy hqx
    have hnotdvdD : ¬ q ∣ d := by
      intro hdiv
      have hle := Nat.le_of_dvd hdpos hdiv
      omega
    have hdvdSum : q ∣ x + y + 1 := by
      rcases hq.dvd_mul.mp hdvdDiff with h | h
      · exact absurd h hnotdvdD
      · exact h
    have hpos : 0 < x + y + 1 := by omega
    have hlt : x + y + 1 < 2 * q := by omega
    rcases hdvdSum with ⟨k, hk⟩
    have hkpos : 0 < k := by
      by_contra hk0
      have hkz : k = 0 := by omega
      subst k
      omega
    have hklt : k < 2 := by
      by_contra hk2
      have hk2' : 2 ≤ k := by omega
      nlinarith
    have hk1 : k = 1 := by omega
    subst k
    simpa using hk
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact hpair a b hlt hbq hqa hqb
  · have := hpair b a hgt haq hqb hqa
    omega

/-- A quadratic `x^2+x+1` has at most two roots modulo a prime in `[0,q)`. -/
lemma quadratic_roots_card_le_two {q : ℕ} (hq : q.Prime) :
    ((Finset.range q).filter (fun s => q ∣ s ^ 2 + s + 1)).card ≤ 2 := by
  classical
  by_contra hcard
  have hgt : 2 < ((Finset.range q).filter (fun s => q ∣ s ^ 2 + s + 1)).card := by omega
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hgt
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  have hc' := Finset.mem_filter.mp hc
  have haq : a < q := Finset.mem_range.mp ha'.1
  have hbq : b < q := Finset.mem_range.mp hb'.1
  have hcq : c < q := Finset.mem_range.mp hc'.1
  have hsumab := quadratic_roots_sum_eq_pred hq haq hbq ha'.2 hb'.2 hab
  have hsumac := quadratic_roots_sum_eq_pred hq haq hcq ha'.2 hc'.2 hac
  omega

/-- In the unique mod-3 source, single-non-squarefree setting, the unique
`1 mod 3` source can never be the largest support prime. -/
theorem unique_mod3_source_not_largest {m q : ℕ}
    (hm0 : m ≠ 0)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (h3 : 3 ∈ m.primeFactors)
    (huniq : mod3OnePrimes m = {q})
    (honly : ∀ r ∈ m.primeFactors, r ≠ q → m.factorization r = 1)
    (hqS : q ∈ m.primeFactors)
    (hmax : ∀ p ∈ m.primeFactors, p ≤ q) : False := by
  classical
  have hqPrime : q.Prime := Nat.prime_of_mem_primeFactors hqS
  have : Fact q.Prime := ⟨hqPrime⟩
  -- `q` is clean because it is the largest support prime.
  have hclean : ∀ r ∈ m.primeFactors, r ≠ q → ¬ q ∣ r - 1 := by
    intro r hr hrq hdiv
    have hrle : r ≤ q := hmax r hr
    have hrlt : r < q := lt_of_le_of_ne hrle hrq
    have hrpos : 0 < r - 1 := by
      have hr2 := (Nat.prime_of_mem_primeFactors hr).two_le
      omega
    have hle : q ≤ r - 1 := Nat.le_of_dvd hrpos hdiv
    omega
  -- Exact balance at q: all incoming weight equals `2 v_q(m) - 1`.
  have hwq : weightedInSum m q = 2 * m.factorization q - 1 :=
    weightedInSum_eq_two_mul_factorization_sub_one_of_clean hm0 heq hqS hclean
  -- Lower bound from the unique mod-3 source: `9 ≤ 2 v_q(m) + 1`.
  have hthreele := unique_mod3_source_pow_le hm0 heq h3 huniq
  have ha3 : 1 ≤ m.factorization 3 :=
    (Nat.prime_of_mem_primeFactors h3).factorization_pos_of_dvd hm0
      (Nat.dvd_of_mem_primeFactors h3)
  have hqexp : 9 ≤ 2 * m.factorization q + 1 := by
    have : (3:ℕ) ^ 2 ≤ 3 ^ (2 * m.factorization 3) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at this
    exact le_trans this hthreele
  -- Upper bound: at most two squarefree sources can point to q, each with weight ≤ 2.
  let E := (m.primeFactors.erase q).filter (fun s => q ∣ s ^ 2 + s + 1)
  have hEcard : E.card ≤ 2 := by
    have hsub : E ⊆ (Finset.range q).filter (fun s => q ∣ s ^ 2 + s + 1) := by
      intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsErase, hsdiv⟩
      have hsS : s ∈ m.primeFactors := Finset.mem_of_mem_erase hsErase
      have hsq : s ≠ q := (Finset.mem_erase.mp hsErase).1
      have hsle : s ≤ q := hmax s hsS
      have hslt : s < q := lt_of_le_of_ne hsle hsq
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hslt, hsdiv⟩
    exact le_trans (Finset.card_le_card hsub) (quadratic_roots_card_le_two hqPrime)
  have hsum_le_four : weightedInSum m q ≤ 4 := by
    have hsplit := Finset.add_sum_erase m.primeFactors (fun s => edgeVal m s q) hqS
    have hself0 : edgeVal m q q = 0 := edgeVal_self_eq_zero hqPrime
    have hsumErase : weightedInSum m q = ∑ s ∈ m.primeFactors.erase q, edgeVal m s q := by
      unfold weightedInSum
      rw [← hsplit]
      simp [hself0]
    rw [hsumErase]
    -- terms outside E vanish; terms in E are at most 2
    have hEq : ∑ s ∈ m.primeFactors.erase q, edgeVal m s q
        = ∑ s ∈ E, edgeVal m s q := by
      symm
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun s hs => ?_)
      by_cases hcond : q ∣ s ^ 2 + s + 1
      · simp [hcond]
      · have hsS : s ∈ m.primeFactors := Finset.mem_of_mem_erase hs
        have hsq : s ≠ q := (Finset.mem_erase.mp hs).1
        have hfac1 : m.factorization s = 1 := honly s hsS hsq
        have hsPrime := Nat.prime_of_mem_primeFactors hsS
        have hsig : sigma 1 (s ^ (2 * m.factorization s)) = s ^ 2 + s + 1 := by
          rw [hfac1, mul_one]
          rw [ArithmeticFunction.sigma_one_apply_prime_pow hsPrime]
          norm_num [Finset.sum_range_succ, pow_zero, pow_one, pow_two]
          ring
        have hedge0 : edgeVal m s q = 0 := by
          unfold edgeVal
          rw [hsig]
          exact padicValNat.eq_zero_of_not_dvd hcond
        simp [hcond, hedge0]
    rw [hEq]
    have hbound_each : ∀ s ∈ E, edgeVal m s q ≤ 2 := by
      intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsErase, hsdiv⟩
      have hsS : s ∈ m.primeFactors := Finset.mem_of_mem_erase hsErase
      have hsq : s ≠ q := (Finset.mem_erase.mp hsErase).1
      have hsle : s ≤ q := hmax s hsS
      have hslt : s < q := lt_of_le_of_ne hsle hsq
      have hfac1 : m.factorization s = 1 := honly s hsS hsq
      have hsPrime := Nat.prime_of_mem_primeFactors hsS
      have hsig : sigma 1 (s ^ (2 * m.factorization s)) = s ^ 2 + s + 1 := by
        rw [hfac1, mul_one]
        rw [ArithmeticFunction.sigma_one_apply_prime_pow hsPrime]
        norm_num [Finset.sum_range_succ, pow_zero, pow_one, pow_two]
        ring
      by_contra hgt
      have hedge3 : 3 ≤ edgeVal m s q := by omega
      have hnonzero : s ^ 2 + s + 1 ≠ 0 := by positivity
      have hdvd3 : q ^ 3 ∣ s ^ 2 + s + 1 := by
        unfold edgeVal at hedge3
        rw [hsig] at hedge3
        exact (padicValNat_dvd_iff_le (p := q) (a := s ^ 2 + s + 1) hnonzero).mpr hedge3
      have hle3 : q ^ 3 ≤ s ^ 2 + s + 1 :=
        Nat.le_of_dvd (by positivity) hdvd3
      have hsge : 2 ≤ s := hsPrime.two_le
      have hq2 := hqPrime.two_le
      have hltval : s ^ 2 + s + 1 < q ^ 3 := by
        have hsltq2 : s ^ 2 + s + 1 < q ^ 2 := by nlinarith
        have hq2lt3 : q ^ 2 < q ^ 3 := by nlinarith
        exact lt_trans hsltq2 hq2lt3
      omega
    have hsumBound := Finset.sum_le_card_nsmul E (fun s => edgeVal m s q) 2 hbound_each
    have hsumBound' : ∑ s ∈ E, edgeVal m s q ≤ E.card * 2 := by
      simpa using hsumBound
    have hE2 : E.card * 2 ≤ 2 * 2 := Nat.mul_le_mul_right 2 hEcard
    omega
  omega

/-- Consequently there is a largest support prime `R > q`, necessarily `2 mod 3`,
whose entire incoming weight is supplied by `q` and equals `1`. -/
theorem unique_mod3_source_exists_larger_mod_two {m q : ℕ}
    (hm0 : m ≠ 0) (hodd : Odd m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (h3 : 3 ∈ m.primeFactors)
    (huniq : mod3OnePrimes m = {q})
    (honly : ∀ r ∈ m.primeFactors, r ≠ q → m.factorization r = 1)
    (hqS : q ∈ m.primeFactors) :
    ∃ R ∈ m.primeFactors, q < R ∧ R % 3 = 2 ∧ edgeVal m q R = 1 := by
  classical
  let S := m.primeFactors
  have hne : S.Nonempty := ⟨q, hqS⟩
  let R := S.max' hne
  have hRS : R ∈ S := Finset.max'_mem S hne
  have hmax : ∀ p ∈ S, p ≤ R := fun p hp => Finset.le_max' S p hp
  have hqmax_not : ¬ (∀ p ∈ S, p ≤ q) := by
    intro hle
    exact unique_mod3_source_not_largest hm0 heq h3 huniq honly hqS hle
  have hqR : q < R := by
    by_contra hnot
    have hRq : R ≤ q := by omega
    apply hqmax_not
    intro p hp
    exact le_trans (hmax p hp) hRq
  have hRqne : R ≠ q := ne_of_gt hqR
  have hRprime : R.Prime := Nat.prime_of_mem_primeFactors (by simpa [S] using hRS)
  have hqmem : q ∈ mod3OnePrimes m := by rw [huniq]; simp
  have hqmod : q % 3 = 1 := (Finset.mem_filter.mp hqmem).2
  have hqS' : q ∈ m.primeFactors := (Finset.mem_filter.mp hqmem).1
  have hqgt3 : 3 < q := by
    have hq2 : 2 ≤ q := (Nat.prime_of_mem_primeFactors hqS').two_le
    omega
  have hRmod : R % 3 = 2 := by
    have hlt := Nat.mod_lt R (by norm_num : 0 < 3)
    have hne0 : R % 3 ≠ 0 := by
      intro h0
      have hdvd : 3 ∣ R := Nat.dvd_of_mod_eq_zero h0
      have hReq : R = 3 := by
        have h3prime : Nat.Prime 3 := by norm_num
        exact ((Nat.prime_dvd_prime_iff_eq h3prime hRprime).mp hdvd).symm
      omega
    have hne1 : R % 3 ≠ 1 := by
      intro h1
      have hRmem : R ∈ mod3OnePrimes m :=
        Finset.mem_filter.mpr ⟨by simpa [S] using hRS, h1⟩
      rw [huniq] at hRmem
      simp at hRmem
      exact hRqne hRmem
    omega
  have hRfac : m.factorization R = 1 := honly R (by simpa [S] using hRS) hRqne
  have hsupply := unique_mod3_source_mod_two_weighted_eq_edgeVal
    hm0 hodd heq huniq honly (by simpa [S] using hRS) hRmod
  have hmaxbal := weightedInSum_eq_two_mul_factorization_sub_one_of_max
    hm0 heq (by simpa [S] using hRS) (by simpa [S] using hmax)
  rw [hRfac] at hmaxbal
  norm_num at hmaxbal
  refine ⟨R, by simpa [S] using hRS, hqR, hRmod, ?_⟩
  omega

/-- In the single-non-squarefree setting, the total incoming weight at `q`
coming from support primes below `q` is at most `4`. -/
lemma sum_edges_below_q_le_four {m q : ℕ}
    (hqPrime : q.Prime)
    (honly : ∀ r ∈ m.primeFactors, r ≠ q → m.factorization r = 1) :
    ∑ s ∈ m.primeFactors.filter (fun s => s < q), edgeVal m s q ≤ 4 := by
  classical
  have : Fact q.Prime := ⟨hqPrime⟩
  let F := m.primeFactors.filter (fun s => s < q)
  let E := F.filter (fun s => q ∣ s ^ 2 + s + 1)
  have hEcard : E.card ≤ 2 := by
    have hsub : E ⊆ (Finset.range q).filter (fun s => q ∣ s ^ 2 + s + 1) := by
      intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsF, hsdiv⟩
      have hslt : s < q := (Finset.mem_filter.mp hsF).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hslt, hsdiv⟩
    exact le_trans (Finset.card_le_card hsub) (quadratic_roots_card_le_two hqPrime)
  have hEq : ∑ s ∈ F, edgeVal m s q = ∑ s ∈ E, edgeVal m s q := by
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    have hslt : s < q := (Finset.mem_filter.mp hs).2
    have hsS : s ∈ m.primeFactors := (Finset.mem_filter.mp hs).1
    have hsq : s ≠ q := by omega
    by_cases hcond : q ∣ s ^ 2 + s + 1
    · simp [hcond]
    · have hfac1 : m.factorization s = 1 := honly s hsS hsq
      have hsPrime := Nat.prime_of_mem_primeFactors hsS
      have hsig : sigma 1 (s ^ (2 * m.factorization s)) = s ^ 2 + s + 1 := by
        rw [hfac1, mul_one]
        rw [ArithmeticFunction.sigma_one_apply_prime_pow hsPrime]
        norm_num [Finset.sum_range_succ, pow_zero, pow_one, pow_two]
        ring
      have hedge0 : edgeVal m s q = 0 := by
        unfold edgeVal
        rw [hsig]
        exact padicValNat.eq_zero_of_not_dvd hcond
      simp [hcond, hedge0]
  rw [hEq]
  have hbound_each : ∀ s ∈ E, edgeVal m s q ≤ 2 := by
    intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hsF, hdiv⟩
    have hslt : s < q := (Finset.mem_filter.mp hsF).2
    have hsS : s ∈ m.primeFactors := (Finset.mem_filter.mp hsF).1
    have hsq : s ≠ q := by omega
    have hfac1 : m.factorization s = 1 := honly s hsS hsq
    have hsPrime := Nat.prime_of_mem_primeFactors hsS
    have hsig : sigma 1 (s ^ (2 * m.factorization s)) = s ^ 2 + s + 1 := by
      rw [hfac1, mul_one]
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hsPrime]
      norm_num [Finset.sum_range_succ, pow_zero, pow_one, pow_two]
      ring
    by_contra hgt
    have hedge3 : 3 ≤ edgeVal m s q := by omega
    have hnonzero : s ^ 2 + s + 1 ≠ 0 := by positivity
    have hdvd3 : q ^ 3 ∣ s ^ 2 + s + 1 := by
      unfold edgeVal at hedge3
      rw [hsig] at hedge3
      exact (padicValNat_dvd_iff_le (p := q) (a := s ^ 2 + s + 1) hnonzero).mpr hedge3
    have hle3 : q ^ 3 ≤ s ^ 2 + s + 1 := Nat.le_of_dvd (by positivity) hdvd3
    have hsge : 2 ≤ s := hsPrime.two_le
    have hq2 := hqPrime.two_le
    have hltval : s ^ 2 + s + 1 < q ^ 3 := by
      have hsltq2 : s ^ 2 + s + 1 < q ^ 2 := by nlinarith
      have hq2lt3 : q ^ 2 < q ^ 3 := by nlinarith
      exact lt_trans hsltq2 hq2lt3
    omega
  have hsumBound := Finset.sum_le_card_nsmul E (fun s => edgeVal m s q) 2 hbound_each
  have hsumBound' : ∑ s ∈ E, edgeVal m s q ≤ E.card * 2 := by simpa using hsumBound
  have hE2 : E.card * 2 ≤ 2 * 2 := Nat.mul_le_mul_right 2 hEcard
  omega

/-- If `q` is the second-largest support prime, then the largest prime `R > q`
must have an edge back to `q`, and its weight is at least `2 v_q(m) - 5 ≥ 3`. -/
theorem unique_mod3_source_second_largest_forces_back_edge {m q R : ℕ}
    (hm0 : m ≠ 0)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (h3 : 3 ∈ m.primeFactors)
    (huniq : mod3OnePrimes m = {q})
    (honly : ∀ r ∈ m.primeFactors, r ≠ q → m.factorization r = 1)
    (hqS : q ∈ m.primeFactors) (hR : R ∈ m.primeFactors)
    (hqR : q < R)
    (habove : ∀ s ∈ m.primeFactors, q < s → s = R) :
    2 * m.factorization q - 5 ≤ edgeVal m R q ∧ 3 ≤ edgeVal m R q := by
  classical
  have hqPrime : q.Prime := Nat.prime_of_mem_primeFactors hqS
  have hRPrime : R.Prime := Nat.prime_of_mem_primeFactors hR
  have hRq : R ≠ q := ne_of_gt hqR
  have hqmem : q ∈ mod3OnePrimes m := by rw [huniq]; simp
  have hqmod : q % 3 = 1 := (Finset.mem_filter.mp hqmem).2
  have hqgt3 : 3 < q := by
    have hq2 : 2 ≤ q := hqPrime.two_le
    omega
  have hqge4 : 4 ≤ m.factorization q := by
    have hle := unique_mod3_source_pow_le hm0 heq h3 huniq
    have ha3 : 1 ≤ m.factorization 3 :=
      (Nat.prime_of_mem_primeFactors h3).factorization_pos_of_dvd hm0
        (Nat.dvd_of_mem_primeFactors h3)
    have h9 : 9 ≤ 2 * m.factorization q + 1 := by
      have : (3:ℕ) ^ 2 ≤ 3 ^ (2 * m.factorization 3) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at this
      exact le_trans this hle
    omega
  let F := m.primeFactors.filter (fun s => s < q)
  have hFle : ∑ s ∈ F, edgeVal m s q ≤ 4 :=
    sum_edges_below_q_le_four hqPrime honly
  have hself0 : edgeVal m q q = 0 := edgeVal_self_eq_zero hqPrime
  have hsumErase : weightedInSum m q = ∑ s ∈ m.primeFactors.erase q, edgeVal m s q := by
    unfold weightedInSum
    rw [← Finset.add_sum_erase m.primeFactors (fun s => edgeVal m s q) hqS]
    simp [hself0]
  have hnotdiv : ¬ q ∣ R - 1 := by
    intro hdiv
    have hedge0 : edgeVal m R q = 0 := by
      by_contra hne
      have hpos : 0 < edgeVal m R q := Nat.pos_of_ne_zero hne
      have hedge : primeEdge m R q :=
        (primeEdge_iff_edgeVal_pos hqPrime hRPrime.ne_zero).mpr hpos
      have hcrit := (primeEdge_iff_order_dvd_or_dvd_sub_one hqPrime hRPrime (ne_of_lt hqR)).mp hedge
      rcases hcrit with ⟨_, hqdvd⟩ | ⟨hnot, _⟩
      · have hRfac1 : m.factorization R = 1 := honly R hR hRq
        rw [hRfac1] at hqdvd
        have hqeq3 : q = 3 := by
          have h3prime : Nat.Prime 3 := by norm_num
          exact (Nat.prime_dvd_prime_iff_eq hqPrime h3prime).mp (by simpa using hqdvd)
        omega
      · exact hnot hdiv
    have hstrong := two_mul_factorization_le_weightedInSum_of_dvd_sub_one
      heq hqS hR hRq hdiv
    have hupper : weightedInSum m q ≤ 4 := by
      rw [hsumErase]
      have hsub : m.primeFactors.erase q ⊆ F ∪ {R} := by
        intro s hs
        have hsS : s ∈ m.primeFactors := Finset.mem_of_mem_erase hs
        have hsq : s ≠ q := (Finset.mem_erase.mp hs).1
        by_cases hslt : s < q
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hsS, hslt⟩)
        · have hqs : q < s := by omega
          have hsR : s = R := habove s hsS hqs
          exact Finset.mem_union_right _ (by simp [hsR])
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun s => edgeVal m s q) hsub
        (by intro s hs _; exact Nat.zero_le _)
      have hRnotF : R ∉ F := by
        simp [F]; omega
      have hunion : ∑ s ∈ F ∪ {R}, edgeVal m s q = ∑ s ∈ F, edgeVal m s q + edgeVal m R q := by
        rw [Finset.sum_union (by simp [hRnotF])]
        simp
      rw [hunion] at hle
      omega
    omega
  have hclean : ∀ s ∈ m.primeFactors, s ≠ q → ¬ q ∣ s - 1 := by
    intro s hsS hsq hdiv
    by_cases hslt : s < q
    · have hsPrime := Nat.prime_of_mem_primeFactors hsS
      have hpos : 0 < s - 1 := by
        have := hsPrime.two_le
        omega
      have hle := Nat.le_of_dvd hpos hdiv
      omega
    · have hqs : q < s := by omega
      have hsR : s = R := habove s hsS hqs
      exact hnotdiv (by simpa [hsR] using hdiv)
  have hcleanbal := weightedInSum_eq_two_mul_factorization_sub_one_of_clean
    hm0 heq hqS hclean
  have hupper : weightedInSum m q ≤ 4 + edgeVal m R q := by
    rw [hsumErase]
    have hsub : m.primeFactors.erase q ⊆ F ∪ {R} := by
      intro s hs
      have hsS : s ∈ m.primeFactors := Finset.mem_of_mem_erase hs
      have hsq : s ≠ q := (Finset.mem_erase.mp hs).1
      by_cases hslt : s < q
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hsS, hslt⟩)
      · have hqs : q < s := by omega
        have hsR : s = R := habove s hsS hqs
        exact Finset.mem_union_right _ (by simp [hsR])
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun s => edgeVal m s q) hsub
      (by intro s hs _; exact Nat.zero_le _)
    have hRnotF : R ∉ F := by simp [F]; omega
    have hunion : ∑ s ∈ F ∪ {R}, edgeVal m s q = ∑ s ∈ F, edgeVal m s q + edgeVal m R q := by
      rw [Finset.sum_union (by simp [hRnotF])]
      simp
    rw [hunion] at hle
    omega
  have hlow : 2 * m.factorization q - 5 ≤ edgeVal m R q := by omega
  refine ⟨hlow, ?_⟩
  omega

/-- The unique mod-3 source cannot even be the second-largest support prime. -/
theorem unique_mod3_source_not_second_largest {m q R : ℕ}
    (hm0 : m ≠ 0) (hodd : Odd m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (h3 : 3 ∈ m.primeFactors)
    (huniq : mod3OnePrimes m = {q})
    (honly : ∀ r ∈ m.primeFactors, r ≠ q → m.factorization r = 1)
    (hqS : q ∈ m.primeFactors) (hR : R ∈ m.primeFactors)
    (hqR : q < R)
    (habove : ∀ s ∈ m.primeFactors, q < s → s = R) : False := by
  classical
  have hqPrime : q.Prime := Nat.prime_of_mem_primeFactors hqS
  have hRPrime : R.Prime := Nat.prime_of_mem_primeFactors hR
  have : Fact q.Prime := ⟨hqPrime⟩
  have hRq : R ≠ q := ne_of_gt hqR
  have hqge4 : 4 ≤ m.factorization q := by
    have hle := unique_mod3_source_pow_le hm0 heq h3 huniq
    have ha3 : 1 ≤ m.factorization 3 :=
      (Nat.prime_of_mem_primeFactors h3).factorization_pos_of_dvd hm0
        (Nat.dvd_of_mem_primeFactors h3)
    have h9 : 9 ≤ 2 * m.factorization q + 1 := by
      have : (3:ℕ) ^ 2 ≤ 3 ^ (2 * m.factorization 3) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at this
      exact le_trans this hle
    omega
  -- Largest prime facts: R ≡ 2 mod 3 and edgeVal(q,R)=1.
  obtain ⟨R', hR'S, hqR', hR'mod, hqR'edge⟩ :=
    unique_mod3_source_exists_larger_mod_two hm0 hodd heq h3 huniq honly hqS
  have hR'eq : R' = R := habove R' hR'S hqR'
  rw [hR'eq] at hR'mod hqR'edge
  -- Back edge from R to q has weight at least 2a_q-5 = (2a_q+1)-6.
  have hback := unique_mod3_source_second_largest_forces_back_edge
    hm0 heq h3 huniq honly hqS hR hqR habove
  have hback' : 2 * m.factorization q + 1 - 6 ≤ edgeVal m R q := by omega
  -- Since R is squarefree, sigma(R^2) = R^2+R+1, so q^(M-6) divides it.
  have hRfac1 : m.factorization R = 1 := honly R hR hRq
  have hsigR : sigma 1 (R ^ (2 * m.factorization R)) = R ^ 2 + R + 1 := by
    rw [hRfac1, mul_one]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hRPrime]
    norm_num [Finset.sum_range_succ, pow_zero, pow_one, pow_two]
    ring
  have hqpow_dvd : q ^ (2 * m.factorization q + 1 - 6) ∣ R ^ 2 + R + 1 := by
    unfold edgeVal at hback'
    rw [hsigR] at hback'
    have hnonzero : R ^ 2 + R + 1 ≠ 0 := by positivity
    exact (padicValNat_dvd_iff_le (p := q) (a := R ^ 2 + R + 1) hnonzero).mpr hback'
  have hqpow_le : q ^ (2 * m.factorization q + 1 - 6) ≤ R ^ 2 + R + 1 :=
    Nat.le_of_dvd (by positivity) hqpow_dvd
  have hR2 : 2 ≤ R := hRPrime.two_le
  have hltR3 : R ^ 2 + R + 1 < R ^ 3 := by nlinarith
  have hqpow_lt_R3 : q ^ (2 * m.factorization q + 1 - 6) < R ^ 3 :=
    lt_of_le_of_lt hqpow_le hltR3
  -- Edge q → R gives an odd order d≥3 dividing M and R-1, with R | q^d-1.
  have hqRedge_pos : 0 < edgeVal m q R := by omega
  have hqRedge : primeEdge m q R :=
    (primeEdge_iff_edgeVal_pos hRPrime hqPrime.ne_zero).mpr hqRedge_pos
  have hnotRdiv : ¬ R ∣ q - 1 := by
    intro hdiv
    have hpos : 0 < q - 1 := by have := hqPrime.two_le; omega
    have hle := Nat.le_of_dvd hpos hdiv
    omega
  have hcon := primeEdge_order_constraints_of_not_dvd_sub_one
    hRPrime hqPrime (ne_of_gt hqR) hnotRdiv hqRedge
  dsimp only at hcon
  rcases hcon with ⟨hdpos, hdge3, hdodd, hdvd_pm1, hdvd_M, hRdvd⟩
  -- 3 does not divide d because d | R-1 and R ≡ 2 mod 3.
  have hnot3d : ¬ 3 ∣ primeOrder R q := by
    intro h3d
    have hnot3Rm1 : ¬ 3 ∣ R - 1 := by
      intro h3dvd
      have hRmod1 := (dvd_sub_one_iff_mod_eq_one_three hRPrime.pos).mp h3dvd
      omega
    exact hnot3Rm1 (dvd_trans h3d hdvd_pm1)
  -- Since 9 | M and gcd(d,9)=1, we have 9d | M.
  have hM9 : 9 ∣ 2 * m.factorization q + 1 := by
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have hval := unique_mod3_source_weight_ge_two_mul_factorization hm0 heq h3 huniq
    have ha3 : 1 ≤ m.factorization 3 :=
      (Nat.prime_of_mem_primeFactors h3).factorization_pos_of_dvd hm0
        (Nat.dvd_of_mem_primeFactors h3)
    have h9val : 2 ≤ padicValNat 3 (2 * m.factorization q + 1) := by omega
    have h9dvd : 3 ^ 2 ∣ 2 * m.factorization q + 1 :=
      (padicValNat_dvd_iff_le (p := 3) (a := 2 * m.factorization q + 1) (n := 2)
        (by omega)).mpr h9val
    simpa using h9dvd
  have hcop : Nat.Coprime (primeOrder R q) 9 := by
    have h : Nat.Coprime (primeOrder R q) (3 ^ 2) :=
      Nat.Prime.coprime_pow_of_not_dvd (by norm_num : Nat.Prime 3) hnot3d
    simpa using h
  have h9dvdM : 9 * primeOrder R q ∣ 2 * m.factorization q + 1 := by
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hdvd_M hM9
    simpa [Nat.mul_comm] using h
  have h9dle : 9 * primeOrder R q ≤ 2 * m.factorization q + 1 :=
    Nat.le_of_dvd (by omega) h9dvdM
  -- R | q^d - 1 gives R < q^d.
  have hR_lt_qd : R < q ^ primeOrder R q := by
    have hpos : 0 < q ^ primeOrder R q - 1 := by
      have hq2 : 2 ≤ q := hqPrime.two_le
      have hle : q ≤ q ^ primeOrder R q := Nat.le_self_pow (by omega : primeOrder R q ≠ 0) q
      omega
    have hle := Nat.le_of_dvd hpos hRdvd
    omega
  have hR3_lt : R ^ 3 < (q ^ primeOrder R q) ^ 3 := by gcongr
  have hpow_lt : q ^ (2 * m.factorization q + 1 - 6) < q ^ (3 * primeOrder R q) := by
    calc q ^ (2 * m.factorization q + 1 - 6)
        < R ^ 3 := hqpow_lt_R3
      _ < (q ^ primeOrder R q) ^ 3 := hR3_lt
      _ = q ^ (3 * primeOrder R q) := by
            rw [← pow_mul]
            congr 1
            ring
  have hMlt3d : 2 * m.factorization q + 1 - 6 < 3 * primeOrder R q := by
    by_contra hnot
    have hle : 3 * primeOrder R q ≤ 2 * m.factorization q + 1 - 6 := by omega
    have hpowle : q ^ (3 * primeOrder R q) ≤ q ^ (2 * m.factorization q + 1 - 6) :=
      Nat.pow_le_pow_right (by have := hqPrime.two_le; omega) hle
    omega
  omega

/-- Order-divisor facts for a support prime `s > q`: the order `d=ord_s(q)`
satisfies `9d ∣ M`, `3≤d`, `3∤d`, `d` odd, `s ∣ q^d-1`, and `s<q^d`,
where `M=2v_q(m)+1`. -/
lemma larger_target_order_facts {m q s : ℕ}
    (hm0 : m ≠ 0) (hodd : Odd m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (h3 : 3 ∈ m.primeFactors)
    (huniq : mod3OnePrimes m = {q})
    (honly : ∀ r ∈ m.primeFactors, r ≠ q → m.factorization r = 1)
    (hqS : q ∈ m.primeFactors) (hsS : s ∈ m.primeFactors) (hqs : q < s) :
    9 * primeOrder s q ≤ 2 * m.factorization q + 1 ∧
      9 ∣ 2 * m.factorization q + 1 ∧
      3 ≤ primeOrder s q ∧
      Odd (primeOrder s q) ∧
      ¬ 3 ∣ primeOrder s q ∧
      s ∣ q ^ primeOrder s q - 1 ∧
      s < q ^ primeOrder s q := by
  classical
  have hqPrime : q.Prime := Nat.prime_of_mem_primeFactors hqS
  have hsPrime : s.Prime := Nat.prime_of_mem_primeFactors hsS
  have : Fact q.Prime := ⟨hqPrime⟩
  have hsq : s ≠ q := ne_of_gt hqs
  have hqmem : q ∈ mod3OnePrimes m := by rw [huniq]; simp
  have hqmod : q % 3 = 1 := (Finset.mem_filter.mp hqmem).2
  have hq2 := hqPrime.two_le
  have hqgt3 : 3 < q := by omega
  have hs3 : s ≠ 3 := by omega
  have hsmod : s % 3 = 2 := unique_mod3_other_primes_mod_two huniq hsS hs3 hsq
  have hfac1 : m.factorization s = 1 := honly s hsS hsq
  have hdemand : 1 ≤ weightedInSum m s := by
    have h := vertex_demand_le_supply_of_solution heq hsS
    rw [hfac1] at h
    exact h
  have hweighted := unique_mod3_source_mod_two_weighted_eq_edgeVal
    hm0 hodd heq huniq honly hsS hsmod
  have hqSedgepos : 0 < edgeVal m q s := by omega
  have hqSedge : primeEdge m q s :=
    (primeEdge_iff_edgeVal_pos hsPrime hqPrime.ne_zero).mpr hqSedgepos
  have hnot_sdiv : ¬ s ∣ q - 1 := by
    intro hdiv
    have hpos : 0 < q - 1 := by omega
    have hle := Nat.le_of_dvd hpos hdiv
    omega
  have hcon := primeEdge_order_constraints_of_not_dvd_sub_one
    hsPrime hqPrime (ne_of_gt hqs) hnot_sdiv hqSedge
  dsimp only at hcon
  rcases hcon with ⟨hdpos, hdge3, hdodd, hdvd_pm1, hdvd_M, hsdvd⟩
  have hnot3d : ¬ 3 ∣ primeOrder s q := by
    intro h3d
    have hnot3sm1 : ¬ 3 ∣ s - 1 := by
      intro h3dvd
      have hsmod1 := (dvd_sub_one_iff_mod_eq_one_three hsPrime.pos).mp h3dvd
      omega
    exact hnot3sm1 (dvd_trans h3d hdvd_pm1)
  have hM9 : 9 ∣ 2 * m.factorization q + 1 := by
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have hval := unique_mod3_source_weight_ge_two_mul_factorization hm0 heq h3 huniq
    have ha3 : 1 ≤ m.factorization 3 :=
      (Nat.prime_of_mem_primeFactors h3).factorization_pos_of_dvd hm0
        (Nat.dvd_of_mem_primeFactors h3)
    have h9val : 2 ≤ padicValNat 3 (2 * m.factorization q + 1) := by omega
    have h9dvd : 3 ^ 2 ∣ 2 * m.factorization q + 1 :=
      (padicValNat_dvd_iff_le (p := 3) (a := 2 * m.factorization q + 1) (n := 2)
        (by omega)).mpr h9val
    simpa using h9dvd
  have hcop : Nat.Coprime (primeOrder s q) 9 := by
    have h : Nat.Coprime (primeOrder s q) (3 ^ 2) :=
      Nat.Prime.coprime_pow_of_not_dvd (by norm_num : Nat.Prime 3) hnot3d
    simpa using h
  have h9dvdM : 9 * primeOrder s q ∣ 2 * m.factorization q + 1 := by
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hdvd_M hM9
    simpa [Nat.mul_comm] using h
  have h9dle : 9 * primeOrder s q ≤ 2 * m.factorization q + 1 :=
    Nat.le_of_dvd (by omega) h9dvdM
  have hs_lt_qd : s < q ^ primeOrder s q := by
    have hpos : 0 < q ^ primeOrder s q - 1 := by
      have hle : q ≤ q ^ primeOrder s q :=
        Nat.le_self_pow (by omega : primeOrder s q ≠ 0) q
      omega
    have hle := Nat.le_of_dvd hpos hsdvd
    omega
  exact ⟨h9dle, hM9, hdge3, hdodd, hnot3d, hsdvd, hs_lt_qd⟩

/-- A support prime `s > q` in the unique-source single-non-squarefree setting
has its incoming-from-`q` order divisor `d` with `9d ∣ (2v_q(m)+1)`, and its
back-edge weight into `q` is bounded by
`9 * edgeVal(m,s,q) < 2(2v_q(m)+1)+9`. In particular `27 ≤ 2v_q(m)+1`. -/
lemma edgeVal_larger_target_bound {m q s : ℕ}
    (hm0 : m ≠ 0) (hodd : Odd m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (h3 : 3 ∈ m.primeFactors)
    (huniq : mod3OnePrimes m = {q})
    (honly : ∀ r ∈ m.primeFactors, r ≠ q → m.factorization r = 1)
    (hqS : q ∈ m.primeFactors) (hsS : s ∈ m.primeFactors) (hqs : q < s) :
    9 * edgeVal m s q < 2 * (2 * m.factorization q + 1) + 9 ∧
      27 ≤ 2 * m.factorization q + 1 := by
  classical
  have hqPrime : q.Prime := Nat.prime_of_mem_primeFactors hqS
  have hsPrime : s.Prime := Nat.prime_of_mem_primeFactors hsS
  have : Fact q.Prime := ⟨hqPrime⟩
  have : Fact s.Prime := ⟨hsPrime⟩
  have hsq : s ≠ q := ne_of_gt hqs
  have hqmem : q ∈ mod3OnePrimes m := by rw [huniq]; simp
  have hqmod : q % 3 = 1 := (Finset.mem_filter.mp hqmem).2
  have hq2 := hqPrime.two_le
  have hqgt3 : 3 < q := by omega
  have hs3 : s ≠ 3 := by omega
  have hsmod : s % 3 = 2 := unique_mod3_other_primes_mod_two huniq hsS hs3 hsq
  have hfac1 : m.factorization s = 1 := honly s hsS hsq
  -- q must supply s with positive edge weight.
  have hdemand : 1 ≤ weightedInSum m s := by
    have h := vertex_demand_le_supply_of_solution heq hsS
    rw [hfac1] at h
    exact h
  have hweighted := unique_mod3_source_mod_two_weighted_eq_edgeVal
    hm0 hodd heq huniq honly hsS hsmod
  have hqSedgepos : 0 < edgeVal m q s := by omega
  have hqSedge : primeEdge m q s :=
    (primeEdge_iff_edgeVal_pos hsPrime hqPrime.ne_zero).mpr hqSedgepos
  have hnot_sdiv : ¬ s ∣ q - 1 := by
    intro hdiv
    have hpos : 0 < q - 1 := by omega
    have hle := Nat.le_of_dvd hpos hdiv
    omega
  have hcon := primeEdge_order_constraints_of_not_dvd_sub_one
    hsPrime hqPrime (ne_of_gt hqs) hnot_sdiv hqSedge
  dsimp only at hcon
  rcases hcon with ⟨hdpos, hdge3, hdodd, hdvd_pm1, hdvd_M, hsdvd⟩
  -- 3 does not divide the order d.
  have hnot3d : ¬ 3 ∣ primeOrder s q := by
    intro h3d
    have hnot3sm1 : ¬ 3 ∣ s - 1 := by
      intro h3dvd
      have hsmod1 := (dvd_sub_one_iff_mod_eq_one_three hsPrime.pos).mp h3dvd
      omega
    exact hnot3sm1 (dvd_trans h3d hdvd_pm1)
  -- 9 | M.
  have hM9 : 9 ∣ 2 * m.factorization q + 1 := by
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have hval := unique_mod3_source_weight_ge_two_mul_factorization hm0 heq h3 huniq
    have ha3 : 1 ≤ m.factorization 3 :=
      (Nat.prime_of_mem_primeFactors h3).factorization_pos_of_dvd hm0
        (Nat.dvd_of_mem_primeFactors h3)
    have h9val : 2 ≤ padicValNat 3 (2 * m.factorization q + 1) := by omega
    have h9dvd : 3 ^ 2 ∣ 2 * m.factorization q + 1 :=
      (padicValNat_dvd_iff_le (p := 3) (a := 2 * m.factorization q + 1) (n := 2)
        (by omega)).mpr h9val
    simpa using h9dvd
  have hcop : Nat.Coprime (primeOrder s q) 9 := by
    have h : Nat.Coprime (primeOrder s q) (3 ^ 2) :=
      Nat.Prime.coprime_pow_of_not_dvd (by norm_num : Nat.Prime 3) hnot3d
    simpa using h
  have h9dvdM : 9 * primeOrder s q ∣ 2 * m.factorization q + 1 := by
    have h := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop hdvd_M hM9
    simpa [Nat.mul_comm] using h
  have h9dle : 9 * primeOrder s q ≤ 2 * m.factorization q + 1 :=
    Nat.le_of_dvd (by omega) h9dvdM
  have hMge27 : 27 ≤ 2 * m.factorization q + 1 := by omega
  -- s < q^d, hence s^9 < q^M.
  have hs_lt_qd : s < q ^ primeOrder s q := by
    have hpos : 0 < q ^ primeOrder s q - 1 := by
      have hle : q ≤ q ^ primeOrder s q :=
        Nat.le_self_pow (by omega : primeOrder s q ≠ 0) q
      omega
    have hle := Nat.le_of_dvd hpos hsdvd
    omega
  have hs9_lt_qM : s ^ 9 < q ^ (2 * m.factorization q + 1) := by
    have h1 : s ^ 9 < (q ^ primeOrder s q) ^ 9 := by gcongr
    have h2 : (q ^ primeOrder s q) ^ 9 = q ^ (9 * primeOrder s q) := by
      rw [← pow_mul]
      congr 1
      ring
    have h3pow : q ^ (9 * primeOrder s q) ≤ q ^ (2 * m.factorization q + 1) :=
      Nat.pow_le_pow_right (by omega : 1 ≤ q) h9dle
    rw [h2] at h1
    exact lt_of_lt_of_le h1 h3pow
  -- Now bound the back-edge weight e = edgeVal(m,s,q).
  let e := edgeVal m s q
  have hbound_e : 9 * e < 2 * (2 * m.factorization q + 1) + 9 := by
    by_cases he0 : e = 0
    · subst e
      omega
    · have hepos : 0 < e := Nat.pos_of_ne_zero he0
      have hsig : sigma 1 (s ^ (2 * m.factorization s)) = s ^ 2 + s + 1 := by
        rw [hfac1, mul_one]
        rw [ArithmeticFunction.sigma_one_apply_prime_pow hsPrime]
        norm_num [Finset.sum_range_succ, pow_zero, pow_one, pow_two]
        ring
      have hdvdq : q ^ e ∣ s ^ 2 + s + 1 := by
        unfold e edgeVal at *
        rw [hsig]
        have hnonzero : s ^ 2 + s + 1 ≠ 0 := by positivity
        exact (padicValNat_dvd_iff_le (p := q) (a := s ^ 2 + s + 1) hnonzero).mpr
          (by omega)
      have hqpow_le : q ^ e ≤ s ^ 2 + s + 1 :=
        Nat.le_of_dvd (by positivity) hdvdq
      have hle2 : s ^ 2 + s + 1 ≤ 2 * s ^ 2 := by nlinarith
      have hle2q : 2 * s ^ 2 ≤ q * s ^ 2 :=
        Nat.mul_le_mul_right (s ^ 2) hq2
      have hle : q ^ e ≤ q * s ^ 2 := le_trans hqpow_le (le_trans hle2 hle2q)
      have hpowle : (q ^ e) ^ 9 ≤ (q * s ^ 2) ^ 9 := by gcongr
      have hlhs : (q ^ e) ^ 9 = q ^ (9 * e) := by
        rw [← pow_mul]
        congr 1
        ring
      have hrhs : (q * s ^ 2) ^ 9 = q ^ 9 * (s ^ 9) ^ 2 := by
        rw [mul_pow]
        have : (s ^ 2) ^ 9 = (s ^ 9) ^ 2 := by
          rw [← pow_mul, ← pow_mul]
        rw [this]
      have hsquare : (s ^ 9) ^ 2 < (q ^ (2 * m.factorization q + 1)) ^ 2 := by gcongr
      have hmul : q ^ 9 * (s ^ 9) ^ 2 < q ^ 9 * (q ^ (2 * m.factorization q + 1)) ^ 2 :=
        Nat.mul_lt_mul_of_pos_left hsquare (by positivity)
      have htarget : q ^ 9 * (q ^ (2 * m.factorization q + 1)) ^ 2 =
          q ^ (2 * (2 * m.factorization q + 1) + 9) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        ring
      have hpowlt : q ^ (9 * e) < q ^ (2 * (2 * m.factorization q + 1) + 9) := by
        have h0 : (q ^ e) ^ 9 < q ^ (2 * (2 * m.factorization q + 1) + 9) := by
          have hpowle' : (q ^ e) ^ 9 ≤ q ^ 9 * (s ^ 9) ^ 2 := by
            rwa [hrhs] at hpowle
          exact lt_of_le_of_lt hpowle' (lt_of_lt_of_le hmul (le_of_eq htarget))
        simpa [hlhs] using h0
      by_contra hnot
      have hleexp : 2 * (2 * m.factorization q + 1) + 9 ≤ 9 * e := by omega
      have hpowle' := Nat.pow_le_pow_right (by omega : 1 ≤ q) hleexp
      exact (not_lt_of_ge hpowle') hpowlt
  refine ⟨hbound_e, ?_⟩
  exact hMge27

/-- In the unique mod-3 source and unique non-squarefree source setting,
there cannot be exactly two support primes larger than `q`. Hence at least
three support primes are larger than `q`. -/
theorem unique_mod3_source_not_third_largest {m q R1 R2 : ℕ}
    (hm0 : m ≠ 0) (hodd : Odd m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (h3 : 3 ∈ m.primeFactors)
    (huniq : mod3OnePrimes m = {q})
    (honly : ∀ r ∈ m.primeFactors, r ≠ q → m.factorization r = 1)
    (hqS : q ∈ m.primeFactors)
    (hR1S : R1 ∈ m.primeFactors) (hR2S : R2 ∈ m.primeFactors)
    (hqR1 : q < R1) (hR1R2 : R1 < R2)
    (habove : ∀ s ∈ m.primeFactors, q < s → s = R1 ∨ s = R2) : False := by
  classical
  have hqPrime : q.Prime := Nat.prime_of_mem_primeFactors hqS
  have hqR2 : q < R2 := lt_trans hqR1 hR1R2
  -- Uniform upper bound on both back-edge weights from R1 and R2 into q.
  have hb1 := edgeVal_larger_target_bound hm0 hodd heq h3 huniq honly hqS hR1S hqR1
  have hb2 := edgeVal_larger_target_bound hm0 hodd heq h3 huniq honly hqS hR2S hqR2
  rcases hb1 with ⟨he1, _⟩
  rcases hb2 with ⟨he2, hM27⟩
  have hbelowsum := sum_edges_below_q_le_four (m := m) (q := q) hqPrime honly
  let F := m.primeFactors.filter (fun s => s < q)
  have hFsum : (∑ s ∈ F, edgeVal m s q) ≤ 4 := by
    simpa [F] using hbelowsum
  have hsplit : (∑ s ∈ m.primeFactors.erase q, edgeVal m s q) = weightedInSum m q := by
    have h := Finset.add_sum_erase (s := m.primeFactors)
      (f := fun s => edgeVal m s q) hqS
    rw [edgeVal_self_eq_zero (m := m) hqPrime, zero_add] at h
    simpa [weightedInSum] using h
  -- Split the support into primes below q and the exactly two primes above q.
  have hset : m.primeFactors.erase q = F ∪ {R1, R2} := by
    ext s
    constructor
    · intro hs
      rcases Finset.mem_erase.mp hs with ⟨hsq, hsS⟩
      by_cases hlt : s < q
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hsS, hlt⟩)
      · have hgt : q < s := by omega
        rcases habove s hsS hgt with rfl | rfl
        · simp
        · simp
    · intro hs
      rcases Finset.mem_union.mp hs with hsF | hs12
      · have hsS : s ∈ m.primeFactors := (Finset.mem_filter.mp hsF).1
        have hlt : s < q := (Finset.mem_filter.mp hsF).2
        exact Finset.mem_erase.mpr ⟨by omega, hsS⟩
      · have hs12' : s = R1 ∨ s = R2 := by simpa using hs12
        rcases hs12' with rfl | rfl
        · exact Finset.mem_erase.mpr ⟨ne_of_gt hqR1, hR1S⟩
        · exact Finset.mem_erase.mpr ⟨ne_of_gt hqR2, hR2S⟩
  have hdisj : Disjoint F {R1, R2} := by
    rw [Finset.disjoint_left]
    intro s hsF hs12
    have hlt : s < q := (Finset.mem_filter.mp hsF).2
    have hs12' : s = R1 ∨ s = R2 := by simpa using hs12
    rcases hs12' with rfl | rfl <;> omega
  have hsum_eq : weightedInSum m q =
      (∑ s ∈ F, edgeVal m s q) + edgeVal m R1 q + edgeVal m R2 q := by
    rw [← hsplit]
    rw [hset, Finset.sum_union hdisj]
    have hR1neR2 : R1 ≠ R2 := ne_of_lt hR1R2
    rw [Finset.sum_pair hR1neR2]
    ring
  -- Exact balance gives weightedInSum(q) ≥ 2a_q - 1 = M - 2.
  have hbal := weightedInSum_eq_exact_of_solution hm0 heq hqS
  have hlower : 2 * m.factorization q + 1 - 2 ≤ weightedInSum m q := by
    omega
  -- The upper bound from below-q primes (≤4) and the two larger back edges.
  have hupper_lt :
      (∑ s ∈ F, edgeVal m s q) + edgeVal m R1 q + edgeVal m R2 q <
        2 * m.factorization q + 1 - 2 := by
    omega
  omega

/-- In the same setting, there cannot be exactly three support primes larger
than `q` either. Thus `q` has at least four larger support primes. -/
theorem unique_mod3_source_not_fourth_largest {m q R1 R2 R3 : ℕ}
    (hm0 : m ≠ 0) (hodd : Odd m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (h3 : 3 ∈ m.primeFactors)
    (huniq : mod3OnePrimes m = {q})
    (honly : ∀ r ∈ m.primeFactors, r ≠ q → m.factorization r = 1)
    (hqS : q ∈ m.primeFactors)
    (hR1S : R1 ∈ m.primeFactors) (hR2S : R2 ∈ m.primeFactors)
    (hR3S : R3 ∈ m.primeFactors)
    (hqR1 : q < R1) (hR1R2 : R1 < R2) (hR2R3 : R2 < R3)
    (habove : ∀ s ∈ m.primeFactors, q < s → s = R1 ∨ s = R2 ∨ s = R3) : False := by
  classical
  have hqPrime : q.Prime := Nat.prime_of_mem_primeFactors hqS
  have hqR2 : q < R2 := lt_trans hqR1 hR1R2
  have hqR3 : q < R3 := lt_trans hqR2 hR2R3
  have hb1 := edgeVal_larger_target_bound hm0 hodd heq h3 huniq honly hqS hR1S hqR1
  have hb2 := edgeVal_larger_target_bound hm0 hodd heq h3 huniq honly hqS hR2S hqR2
  have hb3 := edgeVal_larger_target_bound hm0 hodd heq h3 huniq honly hqS hR3S hqR3
  rcases hb1 with ⟨he1, _⟩
  rcases hb2 with ⟨he2, _⟩
  rcases hb3 with ⟨he3, hM27⟩
  have hbelowsum := sum_edges_below_q_le_four (m := m) (q := q) hqPrime honly
  let F := m.primeFactors.filter (fun s => s < q)
  have hFsum : (∑ s ∈ F, edgeVal m s q) ≤ 4 := by
    simpa [F] using hbelowsum
  have hsplit : (∑ s ∈ m.primeFactors.erase q, edgeVal m s q) = weightedInSum m q := by
    have h := Finset.add_sum_erase (s := m.primeFactors)
      (f := fun s => edgeVal m s q) hqS
    rw [edgeVal_self_eq_zero (m := m) hqPrime, zero_add] at h
    simpa [weightedInSum] using h
  have hset : m.primeFactors.erase q = F ∪ {R1, R2, R3} := by
    ext s
    constructor
    · intro hs
      rcases Finset.mem_erase.mp hs with ⟨hsq, hsS⟩
      by_cases hlt : s < q
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hsS, hlt⟩)
      · have hgt : q < s := by omega
        rcases habove s hsS hgt with rfl | rfl | rfl <;> simp
    · intro hs
      rcases Finset.mem_union.mp hs with hsF | hs123
      · have hsS : s ∈ m.primeFactors := (Finset.mem_filter.mp hsF).1
        have hlt : s < q := (Finset.mem_filter.mp hsF).2
        exact Finset.mem_erase.mpr ⟨by omega, hsS⟩
      · have hs123' : s = R1 ∨ s = R2 ∨ s = R3 := by simpa using hs123
        rcases hs123' with rfl | rfl | rfl
        · exact Finset.mem_erase.mpr ⟨ne_of_gt hqR1, hR1S⟩
        · exact Finset.mem_erase.mpr ⟨ne_of_gt hqR2, hR2S⟩
        · exact Finset.mem_erase.mpr ⟨ne_of_gt hqR3, hR3S⟩
  have hdisj : Disjoint F {R1, R2, R3} := by
    rw [Finset.disjoint_left]
    intro s hsF hs123
    have hlt : s < q := (Finset.mem_filter.mp hsF).2
    have hs123' : s = R1 ∨ s = R2 ∨ s = R3 := by simpa using hs123
    rcases hs123' with rfl | rfl | rfl <;> omega
  have hsum3 : (∑ s ∈ ({R1, R2, R3} : Finset ℕ), edgeVal m s q) =
      edgeVal m R1 q + edgeVal m R2 q + edgeVal m R3 q := by
    simp [Finset.sum_insert, ne_of_lt hR1R2, ne_of_lt hR2R3,
      ne_of_lt (lt_trans hR1R2 hR2R3)]
    ring
  have hsum_eq : weightedInSum m q =
      (∑ s ∈ F, edgeVal m s q) + edgeVal m R1 q + edgeVal m R2 q + edgeVal m R3 q := by
    rw [← hsplit, hset, Finset.sum_union hdisj, hsum3]
    ring
  have hbal := weightedInSum_eq_exact_of_solution hm0 heq hqS
  have hlower : 2 * m.factorization q + 1 - 2 ≤ weightedInSum m q := by
    omega
  have hupper_lt :
      (∑ s ∈ F, edgeVal m s q) + edgeVal m R1 q + edgeVal m R2 q + edgeVal m R3 q <
        2 * m.factorization q + 1 - 2 := by
    omega
  omega

/-- In the same setting, there cannot be exactly four support primes larger
than `q`. Thus `q` has at least five larger support primes. -/
theorem unique_mod3_source_not_fifth_largest {m q R1 R2 R3 R4 : ℕ}
    (hm0 : m ≠ 0) (hodd : Odd m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (h3 : 3 ∈ m.primeFactors)
    (huniq : mod3OnePrimes m = {q})
    (honly : ∀ r ∈ m.primeFactors, r ≠ q → m.factorization r = 1)
    (hqS : q ∈ m.primeFactors)
    (hR1S : R1 ∈ m.primeFactors) (hR2S : R2 ∈ m.primeFactors)
    (hR3S : R3 ∈ m.primeFactors) (hR4S : R4 ∈ m.primeFactors)
    (hqR1 : q < R1) (hR1R2 : R1 < R2) (hR2R3 : R2 < R3) (hR3R4 : R3 < R4)
    (habove : ∀ s ∈ m.primeFactors, q < s → s = R1 ∨ s = R2 ∨ s = R3 ∨ s = R4) : False := by
  classical
  have hqPrime : q.Prime := Nat.prime_of_mem_primeFactors hqS
  have hqR2 : q < R2 := lt_trans hqR1 hR1R2
  have hqR3 : q < R3 := lt_trans hqR2 hR2R3
  have hqR4 : q < R4 := lt_trans hqR3 hR3R4
  have hb1 := edgeVal_larger_target_bound hm0 hodd heq h3 huniq honly hqS hR1S hqR1
  have hb2 := edgeVal_larger_target_bound hm0 hodd heq h3 huniq honly hqS hR2S hqR2
  have hb3 := edgeVal_larger_target_bound hm0 hodd heq h3 huniq honly hqS hR3S hqR3
  have hb4 := edgeVal_larger_target_bound hm0 hodd heq h3 huniq honly hqS hR4S hqR4
  rcases hb1 with ⟨he1, _⟩
  rcases hb2 with ⟨he2, _⟩
  rcases hb3 with ⟨he3, _⟩
  rcases hb4 with ⟨he4, hM27⟩
  have hbelowsum := sum_edges_below_q_le_four (m := m) (q := q) hqPrime honly
  let F := m.primeFactors.filter (fun s => s < q)
  have hFsum : (∑ s ∈ F, edgeVal m s q) ≤ 4 := by
    simpa [F] using hbelowsum
  have hsplit : (∑ s ∈ m.primeFactors.erase q, edgeVal m s q) = weightedInSum m q := by
    have h := Finset.add_sum_erase (s := m.primeFactors)
      (f := fun s => edgeVal m s q) hqS
    rw [edgeVal_self_eq_zero (m := m) hqPrime, zero_add] at h
    simpa [weightedInSum] using h
  have hset : m.primeFactors.erase q = F ∪ {R1, R2, R3, R4} := by
    ext s
    constructor
    · intro hs
      rcases Finset.mem_erase.mp hs with ⟨hsq, hsS⟩
      by_cases hlt : s < q
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hsS, hlt⟩)
      · have hgt : q < s := by omega
        rcases habove s hsS hgt with rfl | rfl | rfl | rfl <;> simp
    · intro hs
      rcases Finset.mem_union.mp hs with hsF | hs1234
      · have hsS : s ∈ m.primeFactors := (Finset.mem_filter.mp hsF).1
        have hlt : s < q := (Finset.mem_filter.mp hsF).2
        exact Finset.mem_erase.mpr ⟨by omega, hsS⟩
      · have hs1234' : s = R1 ∨ s = R2 ∨ s = R3 ∨ s = R4 := by simpa using hs1234
        rcases hs1234' with rfl | rfl | rfl | rfl
        · exact Finset.mem_erase.mpr ⟨ne_of_gt hqR1, hR1S⟩
        · exact Finset.mem_erase.mpr ⟨ne_of_gt hqR2, hR2S⟩
        · exact Finset.mem_erase.mpr ⟨ne_of_gt hqR3, hR3S⟩
        · exact Finset.mem_erase.mpr ⟨ne_of_gt hqR4, hR4S⟩
  have hdisj : Disjoint F {R1, R2, R3, R4} := by
    rw [Finset.disjoint_left]
    intro s hsF hs1234
    have hlt : s < q := (Finset.mem_filter.mp hsF).2
    have hs1234' : s = R1 ∨ s = R2 ∨ s = R3 ∨ s = R4 := by simpa using hs1234
    rcases hs1234' with rfl | rfl | rfl | rfl <;> omega
  have hsum4 : (∑ s ∈ ({R1, R2, R3, R4} : Finset ℕ), edgeVal m s q) =
      edgeVal m R1 q + edgeVal m R2 q + edgeVal m R3 q + edgeVal m R4 q := by
    simp [Finset.sum_insert, ne_of_lt hR1R2, ne_of_lt hR2R3, ne_of_lt hR3R4,
      ne_of_lt (lt_trans hR1R2 hR2R3), ne_of_lt (lt_trans hR2R3 hR3R4),
      ne_of_lt (lt_trans (lt_trans hR1R2 hR2R3) hR3R4)]
    ring
  have hsum_eq : weightedInSum m q =
      (∑ s ∈ F, edgeVal m s q) + edgeVal m R1 q + edgeVal m R2 q +
        edgeVal m R3 q + edgeVal m R4 q := by
    rw [← hsplit, hset, Finset.sum_union hdisj, hsum4]
    ring
  have hbal := weightedInSum_eq_exact_of_solution hm0 heq hqS
  have hlower : 2 * m.factorization q + 1 - 2 ≤ weightedInSum m q := by
    omega
  by_cases hMle45 : 2 * m.factorization q + 1 ≤ 45
  · -- For M≤45, each larger target must have order 5, forcing M=45.
    let order_eq_five : ∀ s ∈ m.primeFactors, q < s → primeOrder s q = 5 := by
      intro s hsS hqs
      have hf := larger_target_order_facts hm0 hodd heq h3 huniq honly hqS hsS hqs
      rcases hf with ⟨h9dle, hM9, hdge3, hdodd, hnot3d, hsdvd, hslt⟩
      have hdle5 : primeOrder s q ≤ 5 := by omega
      have hne3 : primeOrder s q ≠ 3 := by
        intro h3eq
        have h33 : 3 ∣ primeOrder s q := by
          rw [h3eq]
        exact hnot3d h33
      have hne4 : primeOrder s q ≠ 4 := by
        intro h4eq
        rw [h4eq] at hdodd
        norm_num at hdodd
      omega
    have hd1 := order_eq_five R1 hR1S hqR1
    have hd2 := order_eq_five R2 hR2S hqR2
    have hd3 := order_eq_five R3 hR3S hqR3
    have hd4 := order_eq_five R4 hR4S hqR4
    have hf1 := larger_target_order_facts hm0 hodd heq h3 huniq honly hqS hR1S hqR1
    rcases hf1 with ⟨h9d1le, _, _, _, _, _, _⟩
    rw [hd1] at h9d1le
    have hM45 : 2 * m.factorization q + 1 = 45 := by omega
    let Phi := q ^ 4 + q ^ 3 + q ^ 2 + q + 1
    have hq1 : 1 ≤ q := by have := hqPrime.two_le; omega
    have hgeom := geom_mul_sub_one (q := q) (n := 5) hq1
    have hsum5 : (∑ i ∈ Finset.range 5, q ^ i) = Phi := by
      simp [Finset.sum_range_succ, Phi]
      ring
    rw [hsum5] at hgeom
    have hident : (q - 1) * Phi = q ^ 5 - 1 := by omega
    have divisor_phi : ∀ s ∈ m.primeFactors, q < s → primeOrder s q = 5 → s ∣ Phi := by
      intro s hsS hqs hsd
      have hf := larger_target_order_facts hm0 hodd heq h3 huniq honly hqS hsS hqs
      rcases hf with ⟨_, _, _, _, _, hsdvd, _⟩
      rw [hsd] at hsdvd
      have hdivprod : s ∣ (q - 1) * Phi := by
        rw [hident]
        exact hsdvd
      have hnot : ¬ s ∣ q - 1 := by
        intro hdiv
        have hpos : 0 < q - 1 := by have := hqPrime.two_le; omega
        have hle := Nat.le_of_dvd hpos hdiv
        omega
      have hsPrime := Nat.prime_of_mem_primeFactors hsS
      exact (hsPrime.dvd_mul.mp hdivprod).resolve_left hnot
    have hd1phi := divisor_phi R1 hR1S hqR1 hd1
    have hd2phi := divisor_phi R2 hR2S hqR2 hd2
    have hd3phi := divisor_phi R3 hR3S hqR3 hd3
    have hd4phi := divisor_phi R4 hR4S hqR4 hd4
    have hR1Prime := Nat.prime_of_mem_primeFactors hR1S
    have hR2Prime := Nat.prime_of_mem_primeFactors hR2S
    have hR3Prime := Nat.prime_of_mem_primeFactors hR3S
    have hR4Prime := Nat.prime_of_mem_primeFactors hR4S
    have hcop12 : Nat.Coprime R1 R2 :=
      (Nat.coprime_primes hR1Prime hR2Prime).mpr (by omega)
    have hp12 : R1 * R2 ∣ Phi :=
      hcop12.mul_dvd_of_dvd_of_dvd hd1phi hd2phi
    have hcop123 : Nat.Coprime (R1 * R2) R3 := by
      rw [Nat.coprime_mul_iff_left]
      exact ⟨(Nat.coprime_primes hR1Prime hR3Prime).mpr (by omega),
        (Nat.coprime_primes hR2Prime hR3Prime).mpr (by omega)⟩
    have hp123 : (R1 * R2) * R3 ∣ Phi :=
      hcop123.mul_dvd_of_dvd_of_dvd hp12 hd3phi
    have hcop1234 : Nat.Coprime ((R1 * R2) * R3) R4 := by
      rw [Nat.coprime_mul_iff_left]
      constructor
      · rw [Nat.coprime_mul_iff_left]
        exact ⟨(Nat.coprime_primes hR1Prime hR4Prime).mpr (by omega),
          (Nat.coprime_primes hR2Prime hR4Prime).mpr (by omega)⟩
      · exact (Nat.coprime_primes hR3Prime hR4Prime).mpr (by omega)
    have hp1234 : ((R1 * R2) * R3) * R4 ∣ Phi :=
      hcop1234.mul_dvd_of_dvd_of_dvd hp123 hd4phi
    have hPhi_pos : 0 < Phi := by positivity
    have hle : ((R1 * R2) * R3) * R4 ≤ Phi := Nat.le_of_dvd hPhi_pos hp1234
    have h1ge : q + 1 ≤ R1 := by omega
    have h2ge : q + 1 ≤ R2 := by omega
    have h3ge : q + 1 ≤ R3 := by omega
    have h4ge : q + 1 ≤ R4 := by omega
    have h12ge : (q + 1) * (q + 1) ≤ R1 * R2 := Nat.mul_le_mul h1ge h2ge
    have h34ge : (q + 1) * (q + 1) ≤ R3 * R4 := Nat.mul_le_mul h3ge h4ge
    have hprod_ge : (q + 1) ^ 4 ≤ ((R1 * R2) * R3) * R4 := by
      calc (q + 1) ^ 4 = ((q + 1) * (q + 1)) * ((q + 1) * (q + 1)) := by ring
        _ ≤ (R1 * R2) * (R3 * R4) := Nat.mul_le_mul h12ge h34ge
        _ = ((R1 * R2) * R3) * R4 := by ring
    have hPhi_lt : Phi < (q + 1) ^ 4 := by
      have hdiff : (q + 1) ^ 4 = Phi + (3 * q ^ 3 + 5 * q ^ 2 + 3 * q) := by
        dsimp [Phi]
        ring
      rw [hdiff]
      have hpos : 0 < 3 * q ^ 3 + 5 * q ^ 2 + 3 * q := by positivity
      omega
    have hgtPhi : Phi < ((R1 * R2) * R3) * R4 := lt_of_lt_of_le hPhi_lt hprod_ge
    exact (not_lt_of_ge hle) hgtPhi
  · -- For M>45, divisibility 9 | M and M odd force M≥63, and the weight sum is too small.
    have hf4 := larger_target_order_facts hm0 hodd heq h3 huniq honly hqS hR4S hqR4
    rcases hf4 with ⟨h9d4le, hM9, hd4ge3, hd4odd, hnot3d4, hsdvd4, hs4lt⟩
    rcases hM9 with ⟨k, hk⟩
    have hMgt45 : 45 < 2 * m.factorization q + 1 := by omega
    have hk6 : k ≠ 6 := by
      intro hk6
      rw [hk6] at hk
      omega
    have hMge63 : 63 ≤ 2 * m.factorization q + 1 := by omega
    have hupper_lt :
        (∑ s ∈ F, edgeVal m s q) + edgeVal m R1 q + edgeVal m R2 q +
          edgeVal m R3 q + edgeVal m R4 q < 2 * m.factorization q + 1 - 2 := by
      omega
    omega

end A228947
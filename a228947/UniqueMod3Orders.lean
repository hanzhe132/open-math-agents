import UniqueMod3Largest

open ArithmeticFunction

namespace A228947

/-- A product of distinct primes each dividing `n` also divides `n`. -/
lemma prod_primes_dvd_of_forall_dvd {t : Finset ℕ} {n : ℕ}
    (h : ∀ s ∈ t, s.Prime ∧ s ∣ n) :
    (∏ s ∈ t, s) ∣ n := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have haP : a.Prime := (h a (Finset.mem_insert_self a t)).1
    have haD : a ∣ n := (h a (Finset.mem_insert_self a t)).2
    have ht : ∀ s ∈ t, s.Prime ∧ s ∣ n := by
      intro s hs
      exact h s (Finset.mem_insert_of_mem hs)
    have hprodD : (∏ s ∈ t, s) ∣ n := ih ht
    have hcop : Nat.Coprime a (∏ s ∈ t, s) := by
      apply Nat.Coprime.prod_right
      intro b hb
      have hbP : b.Prime := (ht b hb).1
      have hne : a ≠ b := by
        intro hEq
        apply ha
        rw [hEq]
        exact hb
      exact (Nat.coprime_primes haP hbP).mpr hne
    have hmul := hcop.mul_dvd_of_dvd_of_dvd haD hprodD
    simpa [Finset.prod_insert ha] using hmul

/-- If `3 ∣ N`, the sum of at most `11` distinct divisors `d` of `N` with
`3 ∤ d` satisfies `3 * ∑ d ≤ 11 * N`. -/
lemma three_mul_sum_le_of_three_dvd {N : ℕ} (hN5 : 5 ≤ N)
    {D : Finset ℕ} (hDsub : ∀ d ∈ D, d ∣ N)
    (hD3 : ∀ d ∈ D, ¬ 3 ∣ d) (hDcard : D.card ≤ 11) (h3N : 3 ∣ N) :
    3 * (∑ d ∈ D, d) ≤ 11 * N := by
  classical
  obtain ⟨k, hk⟩ := h3N
  have hN3k : N = 3 * k := by omega
  have hkpos : 0 < k := by omega
  have hle : ∀ d ∈ D, d ≤ k := by
    intro d hd
    have hdvd : d ∣ 3 * k := by
      simpa [hN3k] using hDsub d hd
    have hcop : Nat.Coprime d 3 := by
      rw [Nat.coprime_comm]
      exact (Nat.prime_three.coprime_iff_not_dvd).mpr (hD3 d hd)
    have hdk : d ∣ k := (hcop.dvd_mul_left).mp hdvd
    exact Nat.le_of_dvd hkpos hdk
  have hsum : ∑ d ∈ D, d ≤ D.card * k := by
    calc
      ∑ d ∈ D, d ≤ ∑ _d ∈ D, k := Finset.sum_le_sum hle
      _ = D.card * k := by simp
  have hcardk : D.card * k ≤ 11 * k := Nat.mul_le_mul_right k hDcard
  omega

/-- If `N` is odd and `3 ∤ N`, the sum of at most `11` distinct divisors `d` of
`N` is at most `3N`. -/
lemma sum_le_three_mul_of_not_three_dvd {N : ℕ} (hN5 : 5 ≤ N) (hoddN : Odd N)
    {D : Finset ℕ} (hDsub : ∀ d ∈ D, d ∣ N)
    (hD3 : ∀ d ∈ D, ¬ 3 ∣ d) (hDcard : D.card ≤ 11) (hnot3N : ¬ 3 ∣ N) :
    (∑ d ∈ D, d) ≤ 3 * N := by
  classical
  have hNmod : N % 2 = 1 := Nat.odd_iff.mp hoddN
  have hrest : ∀ d ∈ D, d ≠ N → 5 * d ≤ N := by
    intro d hd hdne
    have hdvd := hDsub d hd
    obtain ⟨k, hk⟩ := hdvd
    have hk1 : 1 < k := by
      by_contra hnot
      have hk' : k ≤ 1 := by omega
      interval_cases k
      · simp at hk
        omega
      · simp at hk
        omega
    have hkge5 : 5 ≤ k := by
      by_contra hnot
      have hk_le4 : k ≤ 4 := by omega
      interval_cases k
      · have : N % 2 = 0 := by omega
        omega
      · exact absurd (show 3 ∣ N from ⟨d, by omega⟩) hnot3N
      · have : N % 2 = 0 := by omega
        omega
    calc
      5 * d = d * 5 := by ring
      _ ≤ d * k := Nat.mul_le_mul_left d hkge5
      _ = N := hk.symm
  by_cases hNmem : N ∈ D
  · let D0 := D.erase N
    have hD0card : D0.card ≤ 10 := by
      have hc := Finset.card_erase_of_mem hNmem
      have hc' : D0.card = D.card - 1 := by simpa [D0] using hc
      omega
    have hsum_split : ∑ d ∈ D, d = N + ∑ d ∈ D0, d := by
      have := Finset.add_sum_erase D (fun d => d) hNmem
      simpa [D0] using this.symm
    have h5sum0 : 5 * (∑ d ∈ D0, d) ≤ 10 * N := by
      have h1 : 5 * (∑ d ∈ D0, d) = ∑ d ∈ D0, 5 * d := by
        rw [Finset.mul_sum]
      rw [h1]
      have hle : ∀ d ∈ D0, 5 * d ≤ N := by
        intro d hd
        rw [Finset.mem_erase] at hd
        exact hrest d hd.2 hd.1
      have h2 : (∑ d ∈ D0, 5 * d) ≤ ∑ _d ∈ D0, N := Finset.sum_le_sum hle
      have h3 : ∑ _d ∈ D0, N = D0.card * N := by simp
      have h4 : D0.card * N ≤ 10 * N := Nat.mul_le_mul_right N hD0card
      omega
    have h5sum : 5 * (∑ d ∈ D, d) ≤ 15 * N := by
      rw [hsum_split]
      nlinarith
    omega
  · have h5sum : 5 * (∑ d ∈ D, d) ≤ 11 * N := by
      have h1 : 5 * (∑ d ∈ D, d) = ∑ d ∈ D, 5 * d := by
        rw [Finset.mul_sum]
      rw [h1]
      have hle : ∀ d ∈ D, 5 * d ≤ N := by
        intro d hd
        by_cases hdN : d = N
        · subst hdN
          exact False.elim (hNmem hd)
        · exact hrest d hd hdN
      have h2 : (∑ d ∈ D, 5 * d) ≤ ∑ _d ∈ D, N := Finset.sum_le_sum hle
      have h3 : ∑ _d ∈ D, N = D.card * N := by simp
      have h4 : D.card * N ≤ 11 * N := Nat.mul_le_mul_right N hDcard
      omega
    omega

/-- For every larger support prime `s > q`, `9 * ord_s(q)` divides `M`. -/
lemma larger_target_order_nine_mul_dvd {m q s : ℕ}
    (hm0 : m ≠ 0) (hodd : Odd m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (h3 : 3 ∈ m.primeFactors)
    (huniq : mod3OnePrimes m = {q})
    (honly : ∀ r ∈ m.primeFactors, r ≠ q → m.factorization r = 1)
    (hqS : q ∈ m.primeFactors) (hsS : s ∈ m.primeFactors) (hqs : q < s) :
    9 * primeOrder s q ∣ 2 * m.factorization q + 1 := by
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
  exact h9dvdM

/-- A proper divisor of an odd number not divisible by `3` is at most one fifth
of that number. -/
lemma five_mul_le_of_dvd_ne {N d : ℕ} (hN5 : 5 ≤ N) (hoddN : Odd N)
    (hnot3N : ¬ 3 ∣ N) (hdvd : d ∣ N) (hdne : d ≠ N) : 5 * d ≤ N := by
  classical
  obtain ⟨k, hk⟩ := hdvd
  have hkmod : k % 2 = 1 := by
    have hNmod : N % 2 = 1 := Nat.odd_iff.mp hoddN
    rw [hk, Nat.mul_mod] at hNmod
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · rw [h0] at hNmod
      simp at hNmod
    · exact h1
  have hkpos : 0 < k := by
    by_contra hnot
    have hk0 : k = 0 := by omega
    subst k
    simp at hk
    omega
  have hkne1 : k ≠ 1 := by
    intro hk1
    apply hdne
    rw [hk, hk1]
    simp
  have hkge5 : 5 ≤ k := by
    by_contra hnot
    have hk3 : k = 3 := by omega
    apply hnot3N
    refine ⟨d, ?_⟩
    rw [hk, hk3]
    ring
  calc
    5 * d = d * 5 := by ring
    _ ≤ d * k := Nat.mul_le_mul_left d hkge5
    _ = N := hk.symm

/-- If `3 ∤ N`, the sum of at most `K` distinct divisors of `N` is at most
`(K + 4)N / 5`. -/
lemma five_mul_sum_le_of_not_three_dvd {N K : ℕ} (hN5 : 5 ≤ N) (hoddN : Odd N)
    {D : Finset ℕ} (hDsub : ∀ d ∈ D, d ∣ N)
    (hDcard : D.card ≤ K) (hnot3N : ¬ 3 ∣ N) :
    5 * (∑ d ∈ D, d) ≤ (K + 4) * N := by
  classical
  have hrest : ∀ d ∈ D, d ≠ N → 5 * d ≤ N := by
    intro d hd hdne
    exact five_mul_le_of_dvd_ne hN5 hoddN hnot3N (hDsub d hd) hdne
  by_cases hNmem : N ∈ D
  · let D0 := D.erase N
    have hD0card : D0.card ≤ K - 1 := by
      have hc := Finset.card_erase_of_mem hNmem
      have hc' : D0.card = D.card - 1 := by simpa [D0] using hc
      omega
    have hsum_split : ∑ d ∈ D, d = N + ∑ d ∈ D0, d := by
      have := Finset.add_sum_erase D (fun d => d) hNmem
      simpa [D0] using this.symm
    have h5sum0 : 5 * (∑ d ∈ D0, d) ≤ (K - 1) * N := by
      have h1 : 5 * (∑ d ∈ D0, d) = ∑ d ∈ D0, 5 * d := by
        rw [Finset.mul_sum]
      rw [h1]
      have hle : ∀ d ∈ D0, 5 * d ≤ N := by
        intro d hd
        rw [Finset.mem_erase] at hd
        exact hrest d hd.2 hd.1
      have h2 : (∑ d ∈ D0, 5 * d) ≤ ∑ _d ∈ D0, N := Finset.sum_le_sum hle
      have h3 : ∑ _d ∈ D0, N = D0.card * N := by simp
      have h4 : D0.card * N ≤ (K - 1) * N := Nat.mul_le_mul_right N hD0card
      omega
    have h5sum : 5 * (∑ d ∈ D, d) ≤ 5 * N + (K - 1) * N := by
      rw [hsum_split]
      nlinarith
    have hK1 : 5 * N + (K - 1) * N = (K + 4) * N := by
      have hKpos : 1 ≤ K := by
        have hcpos : 0 < D.card := Finset.card_pos.mpr ⟨N, hNmem⟩
        omega
      rw [← Nat.add_mul, show 5 + (K - 1) = K + 4 by omega]
    omega
  · have h5sum : 5 * (∑ d ∈ D, d) ≤ K * N := by
      have h1 : 5 * (∑ d ∈ D, d) = ∑ d ∈ D, 5 * d := by
        rw [Finset.mul_sum]
      rw [h1]
      have hle : ∀ d ∈ D, 5 * d ≤ N := by
        intro d hd
        by_cases hdN : d = N
        · subst hdN
          exact False.elim (hNmem hd)
        · exact hrest d hd hdN
      have h2 : (∑ d ∈ D, 5 * d) ≤ ∑ _d ∈ D, N := Finset.sum_le_sum hle
      have h3 : ∑ _d ∈ D, N = D.card * N := by simp
      have h4 : D.card * N ≤ K * N := Nat.mul_le_mul_right N hDcard
      omega
    have hKN : K * N ≤ (K + 4) * N := Nat.mul_le_mul_right N (by omega)
    omega

/-- If `3 ∣ N` and `N` is odd, the sum of at most `K` distinct divisors of `N`
coprime to `3` is at most `(K + 4)N / 15`. -/
lemma fifteen_mul_sum_le_of_three_dvd {N K : ℕ} (hN5 : 5 ≤ N) (hoddN : Odd N)
    {D : Finset ℕ} (hDsub : ∀ d ∈ D, d ∣ N)
    (hD3 : ∀ d ∈ D, ¬ 3 ∣ d) (hD5 : ∀ d ∈ D, 5 ≤ d)
    (hDcard : D.card ≤ K) (h3N : 3 ∣ N) :
    15 * (∑ d ∈ D, d) ≤ (K + 4) * N := by
  classical
  by_cases hDempty : D = ∅
  · subst D
    simp
  · have hNne : N ≠ 0 := by omega
    let m := ordCompl[3] N
    have hmpos : 0 < m := by
      simpa [m] using Nat.ordCompl_pos (n := N) (p := 3) hNne
    have hmnot3 : ¬ 3 ∣ m := by
      simpa [m] using Nat.not_dvd_ordCompl (p := 3) (by norm_num : Nat.Prime 3) hNne
    have hmul : ordProj[3] N * m = N := by
      simpa [m] using Nat.ordProj_mul_ordCompl_eq_self N 3
    have h3proj : 3 ∣ ordProj[3] N := by
      exact Nat.dvd_ordProj_of_dvd hNne (by norm_num : Nat.Prime 3) h3N
    have hprojge3 : 3 ≤ ordProj[3] N :=
      Nat.le_of_dvd (Nat.ordProj_pos N 3) h3proj
    have h3m : 3 * m ≤ N := by
      calc
        3 * m ≤ ordProj[3] N * m := Nat.mul_le_mul_right m hprojge3
        _ = N := hmul
    have hm_odd : Odd m := by
      have hNmod : N % 2 = 1 := Nat.odd_iff.mp hoddN
      have hprodmod : (ordProj[3] N * m) % 2 = 1 := by
        rw [hmul]
        exact hNmod
      have hprojOdd : Odd (ordProj[3] N) := by
        have hfactor : ordProj[3] N = 3 ^ N.factorization 3 := rfl
        rw [hfactor]
        exact Odd.pow (by norm_num : Odd 3)
      have hpmod : ordProj[3] N % 2 = 1 := Nat.odd_iff.mp hprojOdd
      have hmulmod : (ordProj[3] N % 2) * (m % 2) % 2 = 1 := by
        simpa [Nat.mul_mod] using hprodmod
      rw [hpmod] at hmulmod
      rw [Nat.odd_iff]
      simpa using hmulmod
    have hdm : ∀ d ∈ D, d ∣ m := by
      intro d hd
      exact Nat.dvd_ordCompl_of_dvd_not_dvd (p := 3) (hDsub d hd) (hD3 d hd)
    have hm5 : 5 ≤ m := by
      obtain ⟨d0, hd0⟩ := Finset.nonempty_iff_ne_empty.mpr hDempty
      exact le_trans (hD5 d0 hd0) (Nat.le_of_dvd hmpos (hdm d0 hd0))
    have h5sum : 5 * (∑ d ∈ D, d) ≤ (K + 4) * m :=
      five_mul_sum_le_of_not_three_dvd hm5 hm_odd hdm hDcard hmnot3
    have h15 : 15 * (∑ d ∈ D, d) = 3 * (5 * (∑ d ∈ D, d)) := by ring
    rw [h15]
    calc
      3 * (5 * (∑ d ∈ D, d)) ≤ 3 * ((K + 4) * m) := Nat.mul_le_mul_left 3 h5sum
      _ = (K + 4) * (3 * m) := by ring
      _ ≤ (K + 4) * N := Nat.mul_le_mul_left (K + 4) h3m

/-- In the unique mod-3 source, single-nonsquarefree-source branch, there cannot
be at most seventeen support primes larger than `q`. -/
theorem unique_mod3_source_not_at_most_seventeen_larger {m q : ℕ}
    (hm0 : m ≠ 0) (hodd : Odd m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (h3 : 3 ∈ m.primeFactors)
    (huniq : mod3OnePrimes m = {q})
    (honly : ∀ r ∈ m.primeFactors, r ≠ q → m.factorization r = 1)
    (hqS : q ∈ m.primeFactors)
    (hcardG : (m.primeFactors.filter (fun s => q < s)).card ≤ 17) : False := by
  classical
  let S := m.primeFactors
  let G := S.filter (fun s => q < s)
  let D := G.image (fun s => primeOrder s q)
  have hqPrime : q.Prime := Nat.prime_of_mem_primeFactors hqS
  have hqmem : q ∈ mod3OnePrimes m := by rw [huniq]; simp
  have hqmod : q % 3 = 1 := (Finset.mem_filter.mp hqmem).2
  have hqgt3 : 3 < q := by
    have hq2 := hqPrime.two_le
    have hqne3 : q ≠ 3 := by
      intro h; subst q; norm_num at hqmod
    omega
  have hqge7 : 7 ≤ q := by
    have hqne4 : q ≠ 4 := by intro h; subst q; norm_num at hqPrime
    have hqne5 : q ≠ 5 := by intro h; subst q; norm_num at hqmod
    have hqne6 : q ≠ 6 := by intro h; subst q; norm_num at hqPrime
    omega
  -- Some larger support prime exists.
  obtain ⟨R, hRS, hqR, _, _⟩ :=
    unique_mod3_source_exists_larger_mod_two hm0 hodd heq h3 huniq honly hqS
  have hRG : R ∈ G := Finset.mem_filter.mpr ⟨hRS, hqR⟩
  obtain ⟨h9R, h9dvdR, hdge3R, hdoddR, hnot3R, hRsdvd, hRlt⟩ :=
    larger_target_order_facts hm0 hodd heq h3 huniq honly hqS hRS hqR
  have h9dvdRfull : 9 * primeOrder R q ∣ 2 * m.factorization q + 1 :=
    larger_target_order_nine_mul_dvd hm0 hodd heq h3 huniq honly hqS hRS hqR
  let M := 2 * m.factorization q + 1
  let N := M / 9
  have hM9 : 9 ∣ M := by
    dsimp [M]
    exact dvd_trans (dvd_mul_right 9 (primeOrder R q)) h9dvdRfull
  have hNM : 9 * N = M := by
    dsimp [N]
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel hM9
  have hoddM : Odd M := ⟨m.factorization q, by dsimp [M]⟩
  have hoddN : Odd N := by
    rw [Nat.odd_iff]
    have hmodM : M % 2 = 1 := by dsimp [M]; omega
    omega
  have hNpos : 0 < N := by omega
  have hdRN : primeOrder R q ∣ N := by
    have h9eq : 9 * primeOrder R q ∣ 9 * N := by
      rw [hNM]
      exact h9dvdRfull
    exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 9)).mp h9eq
  have hdRleN : primeOrder R q ≤ N := Nat.le_of_dvd hNpos hdRN
  have hdRne3 : primeOrder R q ≠ 3 := by
    intro h3eq
    have h33 : 3 ∣ primeOrder R q := by
      simpa [h3eq] using (dvd_refl 3 : (3 : ℕ) ∣ 3)
    exact hnot3R h33
  have hdRge5 : 5 ≤ primeOrder R q := by
    rcases hdoddR with ⟨k, hk⟩
    omega
  have hN5 : 5 ≤ N := le_trans hdRge5 hdRleN
  -- Arithmetic properties of the set of larger orders.
  have hDsub : ∀ d ∈ D, d ∣ N := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨s, hsG, rfl⟩
    rcases Finset.mem_filter.mp hsG with ⟨hsS, hqs⟩
    have h9full : 9 * primeOrder s q ∣ 2 * m.factorization q + 1 :=
      larger_target_order_nine_mul_dvd hm0 hodd heq h3 huniq honly hqS hsS hqs
    have h9eq : 9 * primeOrder s q ∣ 9 * N := by
      rw [hNM]
      exact h9full
    exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 9)).mp h9eq
  have hD3 : ∀ d ∈ D, ¬ 3 ∣ d := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨s, hsG, rfl⟩
    rcases Finset.mem_filter.mp hsG with ⟨hsS, hqs⟩
    obtain ⟨_, _, _, _, hnot3, _⟩ :=
      larger_target_order_facts hm0 hodd heq h3 huniq honly hqS hsS hqs
    exact hnot3
  have hDcard : D.card ≤ 17 := by
    exact le_trans Finset.card_image_le hcardG
  -- For each fixed order `d`, the product of the corresponding larger primes
  -- is strictly smaller than `q^d`.
  have hinner_le : ∀ d ∈ D, (∏ s ∈ G.filter (fun s => primeOrder s q = d), s) ≤ q ^ d := by
    intro d hd
    have hdvdall : ∀ s ∈ G.filter (fun s => primeOrder s q = d), s.Prime ∧ s ∣ q ^ d - 1 := by
      intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsG, hord⟩
      rcases Finset.mem_filter.mp hsG with ⟨hsS, hqs⟩
      have hsPrime := Nat.prime_of_mem_primeFactors hsS
      obtain ⟨_, _, _, _, _, hsdvd, _⟩ :=
        larger_target_order_facts hm0 hodd heq h3 huniq honly hqS hsS hqs
      refine ⟨hsPrime, ?_⟩
      simpa [hord] using hsdvd
    have hprodDvd : (∏ s ∈ G.filter (fun s => primeOrder s q = d), s) ∣ q ^ d - 1 :=
      prod_primes_dvd_of_forall_dvd hdvdall
    have hqdgt1 : 1 < q ^ d := by
      have hdne0 : d ≠ 0 := by
        intro hd0
        have hd3d : 3 ∣ d := by rw [hd0]; norm_num
        exact hD3 d hd hd3d
      have hqle : q ≤ q ^ d := Nat.le_self_pow hdne0 q
      omega
    have hpos : 0 < q ^ d - 1 := by omega
    have hle := Nat.le_of_dvd hpos hprodDvd
    omega
  have hprod_le : (∏ s ∈ G, s) ≤ q ^ (∑ d ∈ D, d) := by
    have hfib := Finset.prod_fiberwise_of_maps_to (s := G) (t := D)
      (g := fun s => primeOrder s q) (f := fun s => s)
      (fun s hs => Finset.mem_image.mpr ⟨s, hs, rfl⟩)
    rw [← hfib]
    calc
      ∏ d ∈ D, (∏ s ∈ G.filter (fun s => primeOrder s q = d), s)
          ≤ ∏ d ∈ D, q ^ d := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hinner_le
      _ = q ^ (∑ d ∈ D, d) := by
        rw [Finset.prod_pow_eq_pow_sum]
  -- Individual larger-target edge weights satisfy `q^e ≤ 2 s^2`.
  have hterm : ∀ s ∈ G, q ^ edgeVal m s q ≤ 2 * s ^ 2 := by
    intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hsS, hqs⟩
    have hsPrime := Nat.prime_of_mem_primeFactors hsS
    have : Fact q.Prime := ⟨hqPrime⟩
    have hsne : s ≠ q := ne_of_gt hqs
    have hfac1 : m.factorization s = 1 := honly s hsS hsne
    have hsig : sigma 1 (s ^ (2 * m.factorization s)) = s ^ 2 + s + 1 := by
      rw [hfac1, mul_one]
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hsPrime]
      norm_num [Finset.sum_range_succ, pow_zero, pow_one, pow_two]
      ring
    unfold edgeVal
    rw [hsig]
    have hnonzero : s ^ 2 + s + 1 ≠ 0 := by positivity
    have hdvd : q ^ padicValNat q (s ^ 2 + s + 1) ∣ s ^ 2 + s + 1 :=
      (padicValNat_dvd_iff_le (p := q) (a := s ^ 2 + s + 1) hnonzero).mpr le_rfl
    have hle := Nat.le_of_dvd (by positivity) hdvd
    have hs2 := hsPrime.two_le
    have hquad : s ^ 2 + s + 1 ≤ 2 * s ^ 2 := by nlinarith
    omega
  -- Product inequality for all larger-target weights.
  let W := ∑ s ∈ G, edgeVal m s q
  have hqW_le : q ^ W ≤ 2 ^ G.card * q ^ (2 * (∑ d ∈ D, d)) := by
    calc
      q ^ W = ∏ s ∈ G, q ^ edgeVal m s q := by
        dsimp [W]
        rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ ∏ s ∈ G, (2 * s ^ 2) := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hterm
      _ = 2 ^ G.card * (∏ s ∈ G, s) ^ 2 := by
        rw [Finset.prod_mul_distrib]
        simp [Finset.prod_pow]
      _ ≤ 2 ^ G.card * (q ^ (∑ d ∈ D, d)) ^ 2 := by
        gcongr
      _ = 2 ^ G.card * q ^ (2 * (∑ d ∈ D, d)) := by
        rw [← pow_mul]
        congr 2
        ring
  have hKcard : G.card ≤ 17 := hcardG
  have h2pow : 2 ^ G.card < q ^ 7 := by
    have h1 : 2 ^ G.card ≤ 2 ^ 17 := Nat.pow_le_pow_right (by norm_num) hKcard
    have h2 : 2 ^ 17 < 7 ^ 7 := by norm_num
    have h3 : 7 ^ 7 ≤ q ^ 7 := Nat.pow_le_pow_left hqge7 7
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
  have hqW_lt : q ^ W < q ^ (2 * (∑ d ∈ D, d) + 7) := by
    calc
      q ^ W ≤ 2 ^ G.card * q ^ (2 * (∑ d ∈ D, d)) := hqW_le
      _ < q ^ 7 * q ^ (2 * (∑ d ∈ D, d)) := by
        exact Nat.mul_lt_mul_of_pos_right h2pow (by positivity)
      _ = q ^ (2 * (∑ d ∈ D, d) + 7) := by
        rw [← pow_add]
        congr 1
        ring
  have hWle : W ≤ 2 * (∑ d ∈ D, d) + 6 := by
    by_contra hnot
    have hle : 2 * (∑ d ∈ D, d) + 7 ≤ W := by omega
    have := Nat.pow_le_pow_right (by omega : 1 ≤ q) hle
    exact (not_lt_of_ge this) hqW_lt
  -- Lower bound for `W` from exact balance at `q`.
  let F := S.filter (fun s => s < q)
  have hsplit : weightedInSum m q = (∑ s ∈ F, edgeVal m s q) + W := by
    have hself0 : edgeVal m q q = 0 := edgeVal_self_eq_zero hqPrime
    have hsumErase : weightedInSum m q = ∑ s ∈ S.erase q, edgeVal m s q := by
      unfold weightedInSum
      rw [← Finset.add_sum_erase S (fun s => edgeVal m s q) hqS]
      simp [hself0]
    have hset : S.erase q = F ∪ G := by
      ext s
      constructor
      · intro hs
        rcases Finset.mem_erase.mp hs with ⟨hsq, hsS⟩
        by_cases hlt : s < q
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hsS, hlt⟩)
        · have hgt : q < s := by omega
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hsS, hgt⟩)
      · intro hs
        rcases Finset.mem_union.mp hs with hsF | hsG
        · rcases Finset.mem_filter.mp hsF with ⟨hsS, hlt⟩
          exact Finset.mem_erase.mpr ⟨by omega, hsS⟩
        · rcases Finset.mem_filter.mp hsG with ⟨hsS, hgt⟩
          exact Finset.mem_erase.mpr ⟨by omega, hsS⟩
    have hdisj : Disjoint F G := by
      rw [Finset.disjoint_left]
      intro s hsF hsG
      have hlt := (Finset.mem_filter.mp hsF).2
      have hgt := (Finset.mem_filter.mp hsG).2
      omega
    rw [hsumErase, hset, Finset.sum_union hdisj]
  have hFle : (∑ s ∈ F, edgeVal m s q) ≤ 4 := by
    simpa [F, S] using sum_edges_below_q_le_four (m := m) (q := q) hqPrime honly
  have hwq : weightedInSum m q = 2 * m.factorization q - 1 +
      (supportP m + supportPhi m).factorization q :=
    weightedInSum_eq_exact_of_solution hm0 heq hqS
  have hWlow : 9 * N - 6 ≤ W := by
    have hMlow : 2 * m.factorization q - 1 ≤ weightedInSum m q := by
      rw [hwq]
      omega
    have hMminus : M - 2 ≤ weightedInSum m q := by
      dsimp [M]
      omega
    rw [hsplit] at hMminus
    dsimp [M] at hMminus
    omega
  -- Every element of `D` is at least `5`.
  have hD5 : ∀ d ∈ D, 5 ≤ d := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨s, hsG, rfl⟩
    rcases Finset.mem_filter.mp hsG with ⟨hsS, hqs⟩
    obtain ⟨_, _, hdge3, hdodd, hnot3d, _⟩ :=
      larger_target_order_facts hm0 hodd heq h3 huniq honly hqS hsS hqs
    have hdne3 : primeOrder s q ≠ 3 := by
      intro h3d
      apply hnot3d
      rw [h3d]
    rcases hdodd with ⟨k, hk⟩
    omega
  -- Combine with the refined arithmetic order-sum bounds.
  by_cases h3N : 3 ∣ N
  · have hSd := fifteen_mul_sum_le_of_three_dvd hN5 hoddN hDsub hD3 hD5 hDcard h3N
    have hw : 9 * N - 6 ≤ 2 * (∑ d ∈ D, d) + 6 := le_trans hWlow hWle
    omega
  · have hSd := five_mul_sum_le_of_not_three_dvd hN5 hoddN hDsub hDcard h3N
    have hw : 9 * N - 6 ≤ 2 * (∑ d ∈ D, d) + 6 := le_trans hWlow hWle
    have hN20 : N ≤ 20 := by omega
    have hDnonempty : D.Nonempty :=
      ⟨primeOrder R q, Finset.mem_image.mpr ⟨R, hRG, rfl⟩⟩
    have hDsubsing : D ⊆ {N} := by
      intro d hd
      simp only [Finset.mem_singleton]
      by_contra hdne
      have h5d := five_mul_le_of_dvd_ne hN5 hoddN h3N (hDsub d hd) hdne
      have h5ge := hD5 d hd
      omega
    have hsumle : ∑ d ∈ D, d ≤ N := by
      calc
        ∑ d ∈ D, d ≤ ∑ _d ∈ D, N := Finset.sum_le_sum (fun d hd => by
          have hdN : d = N := by simpa using hDsubsing hd
          omega)
        _ = D.card * N := by simp
        _ ≤ N := by
          have hle1 := Finset.card_le_card hDsubsing
          simp at hle1
          have hpos := Finset.card_pos.mpr hDnonempty
          have hcard1 : D.card = 1 := by omega
          rw [hcard1]
          simp
    omega

/-- At least eighteen support primes lie above the unique mod-3 source `q`. -/
theorem unique_mod3_source_at_least_eighteen_larger {m q : ℕ}
    (hm0 : m ≠ 0) (hodd : Odd m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (h3 : 3 ∈ m.primeFactors)
    (huniq : mod3OnePrimes m = {q})
    (honly : ∀ r ∈ m.primeFactors, r ≠ q → m.factorization r = 1)
    (hqS : q ∈ m.primeFactors) :
    18 ≤ (m.primeFactors.filter (fun s => q < s)).card := by
  classical
  by_contra hnot
  have hle : (m.primeFactors.filter (fun s => q < s)).card ≤ 17 := by omega
  exact unique_mod3_source_not_at_most_seventeen_larger
    hm0 hodd heq h3 huniq honly hqS hle

/-- Consequently, in this branch `ω(m) ≥ 20`. -/
theorem unique_mod3_source_omega_ge_twenty {m q : ℕ}
    (hm0 : m ≠ 0) (hodd : Odd m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (h3 : 3 ∈ m.primeFactors)
    (huniq : mod3OnePrimes m = {q})
    (honly : ∀ r ∈ m.primeFactors, r ≠ q → m.factorization r = 1)
    (hqS : q ∈ m.primeFactors) :
    20 ≤ m.primeFactors.card := by
  classical
  let G := m.primeFactors.filter (fun s => q < s)
  have hG18 : 18 ≤ G.card := by
    simpa [G] using unique_mod3_source_at_least_eighteen_larger
      hm0 hodd heq h3 huniq honly hqS
  have hqPrime : q.Prime := Nat.prime_of_mem_primeFactors hqS
  have hqmem : q ∈ mod3OnePrimes m := by rw [huniq]; simp
  have hqmod : q % 3 = 1 := (Finset.mem_filter.mp hqmem).2
  have hqne3 : q ≠ 3 := by
    intro hq3; subst q; norm_num at hqmod
  have hq2 := hqPrime.two_le
  have hqgt3 : 3 < q := by
    have hqne2 : q ≠ 2 := by intro h; subst q; norm_num at hqmod
    omega
  have h3G : 3 ∉ G := by
    simp [G]
    omega
  have hqG : q ∉ G := by simp [G]
  have h3not : 3 ∉ insert q G := by
    simp [h3G, hqne3.symm]
  have hsub : insert 3 (insert q G) ⊆ m.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact h3
    · rcases Finset.mem_insert.mp hx' with rfl | hxG
      · exact hqS
      · exact (Finset.mem_filter.mp hxG).1
  have hcardsub := Finset.card_le_card hsub
  have hcardins : (insert 3 (insert q G)).card = G.card + 2 := by
    rw [Finset.card_insert_of_notMem h3not, Finset.card_insert_of_notMem hqG]
  omega

end A228947


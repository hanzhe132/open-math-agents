import Mathlib

open ArithmeticFunction

namespace A228947

lemma geom_mul_sub_one_three {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (p - 1) * (∑ i ∈ Finset.range n, p ^ i) + 1 = p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ']
    have h1 : (p - 1) * p ^ n + p ^ n = p * p ^ n := by
      calc (p - 1) * p ^ n + p ^ n = (p - 1 + 1) * p ^ n := by ring
        _ = p * p ^ n := by rw [Nat.sub_add_cancel hp]
    omega

lemma dvd_sub_one_iff_mod_eq_one_three {m : ℕ} (hm : 0 < m) :
    (3 ∣ m - 1) ↔ m % 3 = 1 := by
  constructor
  · intro hd
    have h0 : (m - 1) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hlt : m % 3 < 3 := Nat.mod_lt m (by norm_num)
    omega
  · intro hm1
    apply Nat.dvd_iff_mod_eq_zero.mpr
    have hlt : m % 3 < 3 := Nat.mod_lt m (by norm_num)
    omega

lemma three_dvd_sum_iff_pow_mod {p e : ℕ} (hp1 : 1 ≤ p) (hne : p % 3 ≠ 1) :
    (3 ∣ (∑ i ∈ Finset.range (2 * e + 1), p ^ i)) ↔ p ^ (2 * e + 1) % 3 = 1 := by
  have hgeom := geom_mul_sub_one_three hp1 (2 * e + 1)
  have hpos : 1 ≤ p ^ (2 * e + 1) := Nat.one_le_pow _ _ (by omega)
  have hsub : p ^ (2 * e + 1) - 1 = (p - 1) * (∑ i ∈ Finset.range (2 * e + 1), p ^ i) := by
    omega
  have hnot : ¬ 3 ∣ p - 1 := by
    intro hd
    have h0 : (p - 1) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hlt : p % 3 < 3 := Nat.mod_lt p (by norm_num : 0 < 3)
    omega
  constructor
  · intro h
    have hd : 3 ∣ p ^ (2 * e + 1) - 1 := by
      rw [hsub]
      exact dvd_mul_of_dvd_right h (p - 1)
    exact (dvd_sub_one_iff_mod_eq_one_three (by omega : 0 < p ^ (2 * e + 1))).mp hd
  · intro hm
    have hd : 3 ∣ p ^ (2 * e + 1) - 1 :=
      (dvd_sub_one_iff_mod_eq_one_three (by omega : 0 < p ^ (2 * e + 1))).mpr hm
    rw [hsub] at hd
    have hprime : Nat.Prime 3 := by norm_num
    rcases (Nat.prime_iff.mp hprime).dvd_mul.mp hd with h | h
    · exact absurd h hnot
    · exact h

lemma geom_zero_mod_three {p : ℕ} (hp : p % 3 = 0) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 3 = if n = 0 then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, if_neg (Nat.succ_ne_zero n)]
    by_cases hn : n = 0
    · subst n
      simp
    · have hpow : p ^ n % 3 = 0 := by
        rw [Nat.pow_mod, hp]
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        simp [hnpos.ne']
      rw [if_neg hn, hpow, Nat.add_zero]

lemma geom_one_mod_three {p : ℕ} (hp : p % 3 = 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 3 = n % 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp]
    simp only [one_pow]
    omega

lemma pow_odd_two_mod_three (e : ℕ) : 2 ^ (2 * e + 1) % 3 = 2 := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [show 2 * (e + 1) + 1 = (2 * e + 1) + 2 by ring, pow_add, Nat.mul_mod, ih]
    norm_num

lemma three_dvd_sigma_prime_pow {p e : ℕ} (hp : p.Prime) :
    3 ∣ sigma 1 (p ^ (2 * e)) ↔ p % 3 = 1 ∧ e % 3 = 1 := by
  rw [sigma_one_apply_prime_pow hp, Nat.dvd_iff_mod_eq_zero]
  have hpmod : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by
    have := Nat.mod_lt p (by norm_num : 0 < 3)
    omega
  rcases hpmod with h | h | h
  · have hz := geom_zero_mod_three h (2 * e + 1)
    have hne : 2 * e + 1 ≠ 0 := by omega
    rw [hz, if_neg hne]
    simp [h]
  · rw [geom_one_mod_three h (2 * e + 1)]
    have hiff : (2 * e + 1) % 3 = 0 ↔ e % 3 = 1 := by omega
    rw [hiff]
    simp [h]
  · have hz : (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 3 ≠ 0 := by
      intro hzero
      have hdvd : 3 ∣ (∑ i ∈ Finset.range (2 * e + 1), p ^ i) :=
        Nat.dvd_iff_mod_eq_zero.mpr hzero
      have hp1 : 1 ≤ p := by
        rcases Nat.eq_zero_or_pos p with hp0 | hp1
        · subst p
          simp at h
        · exact hp1
      have hne : p % 3 ≠ 1 := by omega
      have hpow := (three_dvd_sum_iff_pow_mod hp1 hne).mp hdvd
      have hpowmod : p ^ (2 * e + 1) % 3 = 2 := by
        rw [Nat.pow_mod, h]
        exact pow_odd_two_mod_three e
      omega
    simp [hz, h]

lemma three_dvd_sigma_sq_iff (m : ℕ) (hm0 : m ≠ 0) :
    (3 ∣ sigma 1 (m ^ 2)) ↔
      ∃ p ∈ m.primeFactors, p % 3 = 1 ∧ m.factorization p % 3 = 1 := by
  classical
  have h2 : (2 : ℕ) ≠ 0 := by norm_num
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hex : ∀ p ∈ m.primeFactors, (m ^ 2).factorization p = 2 * m.factorization p := by
    intro p hp
    rw [Nat.factorization_pow]
    simp
  have hfac : sigma 1 (m ^ 2) =
      ∏ p ∈ m.primeFactors, sigma 1 (p ^ (2 * m.factorization p)) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hm2,
      Nat.prod_factorization_eq_prod_primeFactors, Nat.primeFactors_pow m h2]
    refine Finset.prod_congr rfl (fun p hp => congr_arg (sigma 1) ?_)
    rw [hex p hp]
  rw [hfac]
  have hprime3 : Nat.Prime 3 := by norm_num
  constructor
  · intro hdvd
    have := (Nat.prime_iff.mp hprime3).dvd_finsetProd_iff
      (S := m.primeFactors)
      (g := fun p => sigma 1 (p ^ (2 * m.factorization p)))
    rw [this] at hdvd
    obtain ⟨p, hp, hdiv⟩ := hdvd
    exact ⟨p, hp, (three_dvd_sigma_prime_pow (Nat.prime_of_mem_primeFactors hp)).mp hdiv⟩
  · rintro ⟨p, hp, hcond⟩
    have hdivp : 3 ∣ sigma 1 (p ^ (2 * m.factorization p)) :=
      (three_dvd_sigma_prime_pow (p := p) (e := m.factorization p)
        (Nat.prime_of_mem_primeFactors hp)).mpr hcond
    exact dvd_trans hdivp
      (Finset.dvd_prod_of_mem (fun q => sigma 1 (q ^ (2 * m.factorization q))) hp)

lemma totient_sq_three (m : ℕ) : Nat.totient (m ^ 2) = m * Nat.totient m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    simp
  have key := Nat.totient_gcd_mul_totient_mul m m
  rw [Nat.gcd_self] at key
  have hpos : 0 < Nat.totient m := Nat.totient_pos.2 h
  rw [sq]
  have : Nat.totient m * Nat.totient (m * m) = Nat.totient m * (m * Nat.totient m) := by
    rw [key]
    ring
  exact Nat.eq_of_mul_eq_mul_left hpos this

lemma three_dvd_imp_of_solution {m : ℕ} (hm : Odd m) (h3m : 3 ∣ m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    ∃ p ∈ m.primeFactors, p % 3 = 1 ∧ m.factorization p % 3 = 1 := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact absurd hm (by decide)
  have h3sig : 3 ∣ sigma 1 (m ^ 2) := by
    rw [heq, totient_sq_three, pow_two]
    exact dvd_add (dvd_mul_of_dvd_left h3m m) (dvd_mul_of_dvd_left h3m (Nat.totient m))
  exact (three_dvd_sigma_sq_iff m hm0).mp h3sig

end A228947

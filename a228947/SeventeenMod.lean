import Mathlib

open ArithmeticFunction

namespace A228947

lemma geom_mul_sub_one_seventeen {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (p - 1) * (∑ i ∈ Finset.range n, p ^ i) + 1 = p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ']
    have h1 : (p - 1) * p ^ n + p ^ n = p * p ^ n := by
      calc (p - 1) * p ^ n + p ^ n = (p - 1 + 1) * p ^ n := by ring
        _ = p * p ^ n := by rw [Nat.sub_add_cancel hp]
    omega

lemma dvd_sub_one_iff_mod_eq_one_seventeen {m : ℕ} (hm : 0 < m) :
    (17 ∣ m - 1) ↔ m % 17 = 1 := by
  constructor
  · intro hd
    have h0 : (m - 1) % 17 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hlt : m % 17 < 17 := Nat.mod_lt m (by norm_num)
    omega
  · intro hm1
    apply Nat.dvd_iff_mod_eq_zero.mpr
    have hlt : m % 17 < 17 := Nat.mod_lt m (by norm_num)
    omega

lemma pow_mod_period_seventeen {p d n q r : ℕ} (hd : p ^ d % 17 = 1)
    (hn : n = d * q + r) : p ^ n % 17 = p ^ r % 17 := by
  rw [hn, pow_add, show p ^ (d * q) = (p ^ d) ^ q by rw [← pow_mul]]
  rw [Nat.mul_mod, Nat.pow_mod, hd]
  simp

lemma geom_zero_mod_seventeen {p : ℕ} (hp : p % 17 = 0) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 17 = if n = 0 then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, if_neg (Nat.succ_ne_zero n)]
    by_cases hn : n = 0
    · subst n
      simp
    · have hpow : p ^ n % 17 = 0 := by
        rw [Nat.pow_mod, hp]
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        simp [hnpos.ne']
      rw [if_neg hn, hpow, Nat.add_zero]

lemma geom_one_mod_seventeen {p : ℕ} (hp : p % 17 = 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 17 = n % 17 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp]
    simp only [one_pow]
    omega

lemma seventeen_dvd_sum_iff_pow_mod {p e : ℕ} (hp1 : 1 ≤ p) (hne : p % 17 ≠ 1) :
    (17 ∣ (∑ i ∈ Finset.range (2 * e + 1), p ^ i)) ↔ p ^ (2 * e + 1) % 17 = 1 := by
  have hgeom := geom_mul_sub_one_seventeen hp1 (2 * e + 1)
  have hpos : 1 ≤ p ^ (2 * e + 1) := Nat.one_le_pow _ _ (by omega)
  have hsub : p ^ (2 * e + 1) - 1 = (p - 1) * (∑ i ∈ Finset.range (2 * e + 1), p ^ i) := by
    omega
  have hnot : ¬ 17 ∣ p - 1 := by
    intro hd
    have h0 : (p - 1) % 17 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hlt : p % 17 < 17 := Nat.mod_lt p (by norm_num : 0 < 17)
    omega
  constructor
  · intro h
    have hd : 17 ∣ p ^ (2 * e + 1) - 1 := by
      rw [hsub]
      exact dvd_mul_of_dvd_right h (p - 1)
    exact (dvd_sub_one_iff_mod_eq_one_seventeen (by omega : 0 < p ^ (2 * e + 1))).mp hd
  · intro hm
    have hd : 17 ∣ p ^ (2 * e + 1) - 1 :=
      (dvd_sub_one_iff_mod_eq_one_seventeen (by omega : 0 < p ^ (2 * e + 1))).mpr hm
    rw [hsub] at hd
    have hprime : Nat.Prime 17 := by norm_num
    rcases (Nat.prime_iff.mp hprime).dvd_mul.mp hd with h | h
    · exact absurd h hnot
    · exact h

lemma small_odd_mod_seventeen (a r : ℕ) (ha : 2 ≤ a ∧ a ≤ 16) (hr : r < 8) :
    a ^ (2 * r + 1) % 17 ≠ 1 := by
  have ha2 : 2 ≤ a := ha.1
  have ha16 : a ≤ 16 := ha.2
  interval_cases a <;> interval_cases r <;> norm_num

lemma geom_non_one_mod_seventeen {p e : ℕ}
    (hp : 2 ≤ p % 17 ∧ p % 17 ≤ 16) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 17 ≠ 0 := by
  have hp1 : 1 ≤ p := by
    by_contra h
    have hp0 : p = 0 := by omega
    subst hp0
    simp at hp
  have hne : p % 17 ≠ 1 := by
    have := hp.1
    omega
  intro hsum0
  have hdvd : 17 ∣ (∑ i ∈ Finset.range (2 * e + 1), p ^ i) :=
    Nat.dvd_iff_mod_eq_zero.mpr hsum0
  have hpow := (seventeen_dvd_sum_iff_pow_mod hp1 hne).mp hdvd
  have ha16 : (p % 17) ^ 16 % 17 = 1 := by
    have hmod := hp
    have ha2 : 2 ≤ p % 17 := hmod.1
    have ha16le : p % 17 ≤ 16 := hmod.2
    interval_cases p % 17 <;> norm_num
  have h16 : p ^ 16 % 17 = 1 := by
    rw [Nat.pow_mod, ha16]
  have hdecomp : 2 * e + 1 = 16 * (e / 8) + (2 * (e % 8) + 1) := by
    have := Nat.div_add_mod e 8
    omega
  rw [pow_mod_period_seventeen h16 hdecomp] at hpow
  have hb : p ^ (2 * (e % 8) + 1) % 17 =
      (p % 17) ^ (2 * (e % 8) + 1) % 17 := by rw [Nat.pow_mod]
  rw [hb] at hpow
  have hsmall : (p % 17) ^ (2 * (e % 8) + 1) % 17 ≠ 1 :=
    small_odd_mod_seventeen (p % 17) (e % 8) hp (Nat.mod_lt e (by norm_num))
  exact hsmall hpow

lemma seventeen_dvd_sigma_prime_pow {p e : ℕ} (hp : p.Prime) :
    17 ∣ sigma 1 (p ^ (2 * e)) ↔ (p % 17 = 1 ∧ e % 17 = 8) := by
  rw [sigma_one_apply_prime_pow hp, Nat.dvd_iff_mod_eq_zero]
  have hpmod : p % 17 = 0 ∨ p % 17 = 1 ∨ (2 ≤ p % 17 ∧ p % 17 ≤ 16) := by
    have := Nat.mod_lt p (by norm_num : 0 < 17)
    omega
  rcases hpmod with h | h | hrest
  · have hz := geom_zero_mod_seventeen h (2 * e + 1)
    have hne : 2 * e + 1 ≠ 0 := by omega
    rw [hz, if_neg hne]
    simp [h]
  · rw [geom_one_mod_seventeen h (2 * e + 1)]
    have hiff : (2 * e + 1) % 17 = 0 ↔ e % 17 = 8 := by omega
    rw [hiff]
    simp [h]
  · have hz := geom_non_one_mod_seventeen (p := p) (e := e) hrest
    have hne1 : p % 17 ≠ 1 := by omega
    simp [hz, hne1]

lemma totient_sq (m : ℕ) : Nat.totient (m ^ 2) = m * Nat.totient m := by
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

lemma seventeen_dvd_sigma_sq_iff (m : ℕ) (hm0 : m ≠ 0) :
    (17 ∣ sigma 1 (m ^ 2)) ↔
      ∃ p ∈ m.primeFactors, p % 17 = 1 ∧ m.factorization p % 17 = 8 := by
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
  have hseventeenprime : Nat.Prime 17 := by norm_num
  constructor
  · intro hdvd
    have := (Nat.prime_iff.mp hseventeenprime).dvd_finsetProd_iff
      (S := m.primeFactors)
      (g := fun p => sigma 1 (p ^ (2 * m.factorization p)))
    rw [this] at hdvd
    obtain ⟨p, hp, hdiv⟩ := hdvd
    exact ⟨p, hp, (seventeen_dvd_sigma_prime_pow (Nat.prime_of_mem_primeFactors hp)).mp hdiv⟩
  · rintro ⟨p, hp, hcond⟩
    have hdivp : 17 ∣ sigma 1 (p ^ (2 * m.factorization p)) :=
      (seventeen_dvd_sigma_prime_pow (p := p) (e := m.factorization p)
        (Nat.prime_of_mem_primeFactors hp)).mpr hcond
    exact dvd_trans hdivp
      (Finset.dvd_prod_of_mem (fun q => sigma 1 (q ^ (2 * m.factorization q))) hp)

lemma seventeen_dvd_imp_of_solution {m : ℕ} (hm : Odd m) (h17m : 17 ∣ m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    ∃ p ∈ m.primeFactors, p % 17 = 1 ∧ m.factorization p % 17 = 8 := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact absurd hm (by decide)
  have h17sig : 17 ∣ sigma 1 (m ^ 2) := by
    rw [heq, totient_sq, pow_two]
    exact dvd_add (dvd_mul_of_dvd_left h17m m) (dvd_mul_of_dvd_left h17m (Nat.totient m))
  exact (seventeen_dvd_sigma_sq_iff m hm0).mp h17sig

end A228947

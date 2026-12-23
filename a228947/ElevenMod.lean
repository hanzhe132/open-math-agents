import Mathlib

open ArithmeticFunction

namespace A228947

lemma geom_mul_sub_one_eleven {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (p - 1) * (∑ i ∈ Finset.range n, p ^ i) + 1 = p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ']
    have h1 : (p - 1) * p ^ n + p ^ n = p * p ^ n := by
      calc (p - 1) * p ^ n + p ^ n = (p - 1 + 1) * p ^ n := by ring
        _ = p * p ^ n := by rw [Nat.sub_add_cancel hp]
    omega

lemma dvd_sub_one_iff_mod_eq_one_eleven {m : ℕ} (hm : 0 < m) :
    (11 ∣ m - 1) ↔ m % 11 = 1 := by
  constructor
  · intro hd
    have h0 : (m - 1) % 11 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hlt : m % 11 < 11 := Nat.mod_lt m (by norm_num)
    omega
  · intro hm1
    apply Nat.dvd_iff_mod_eq_zero.mpr
    have hlt : m % 11 < 11 := Nat.mod_lt m (by norm_num)
    omega

lemma pow_mod_period_eleven {p d n q r : ℕ} (hd : p ^ d % 11 = 1)
    (hn : n = d * q + r) : p ^ n % 11 = p ^ r % 11 := by
  rw [hn, pow_add, show p ^ (d * q) = (p ^ d) ^ q by rw [← pow_mul]]
  rw [Nat.mul_mod, Nat.pow_mod, hd]
  simp

lemma geom_zero_mod_eleven {p : ℕ} (hp : p % 11 = 0) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 11 = if n = 0 then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, if_neg (Nat.succ_ne_zero n)]
    by_cases hn : n = 0
    · subst n
      simp
    · have hpow : p ^ n % 11 = 0 := by
        rw [Nat.pow_mod, hp]
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        simp [hnpos.ne']
      rw [if_neg hn, hpow, Nat.add_zero]

lemma geom_one_mod_eleven {p : ℕ} (hp : p % 11 = 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 11 = n % 11 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp]
    simp only [one_pow]
    omega

lemma pow_two_mod_eleven_neg_one {p : ℕ} (hp : p % 11 = 10) : p ^ 2 % 11 = 1 := by
  rw [pow_two, Nat.mul_mod, hp]

lemma pow_even_mod_eleven_neg_one {p : ℕ} (hp : p % 11 = 10) (k : ℕ) :
    p ^ (2 * k) % 11 = 1 := by
  rw [pow_mul, Nat.pow_mod, pow_two_mod_eleven_neg_one hp, one_pow,
    Nat.mod_eq_of_lt (by norm_num)]

lemma pow_odd_mod_eleven_neg_one {p : ℕ} (hp : p % 11 = 10) (k : ℕ) :
    p ^ (2 * k + 1) % 11 = 10 := by
  rw [show 2 * k + 1 = 1 + 2 * k by ring, pow_add, pow_one, Nat.mul_mod, hp,
    pow_even_mod_eleven_neg_one hp]

lemma geom_neg_one_mod_eleven {p : ℕ} (hp : p % 11 = 10) (e : ℕ) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 11 = 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hsplit : (∑ i ∈ Finset.range (2 * (e + 1) + 1), p ^ i) =
        (∑ i ∈ Finset.range (2 * e + 1), p ^ i) +
          p ^ (2 * e + 1) + p ^ (2 * e + 2) := by
      rw [show 2 * (e + 1) + 1 = 2 * e + 1 + 1 + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    have h1 := ih
    have h2 := pow_odd_mod_eleven_neg_one hp e
    have h3' : p ^ (2 * e + 2) % 11 = 1 := by
      simpa [show 2 * (e + 1) = 2 * e + 2 by ring] using pow_even_mod_eleven_neg_one hp (e + 1)
    rw [hsplit]
    omega

lemma eleven_dvd_sum_iff_pow_mod {p e : ℕ} (hp1 : 1 ≤ p) (hne : p % 11 ≠ 1) :
    (11 ∣ (∑ i ∈ Finset.range (2 * e + 1), p ^ i)) ↔ p ^ (2 * e + 1) % 11 = 1 := by
  have hgeom := geom_mul_sub_one_eleven hp1 (2 * e + 1)
  have hpos : 1 ≤ p ^ (2 * e + 1) := Nat.one_le_pow _ _ (by omega)
  have hsub : p ^ (2 * e + 1) - 1 = (p - 1) * (∑ i ∈ Finset.range (2 * e + 1), p ^ i) := by
    omega
  have hnot : ¬ 11 ∣ p - 1 := by
    intro hd
    have h0 : (p - 1) % 11 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hlt : p % 11 < 11 := Nat.mod_lt p (by norm_num : 0 < 11)
    omega
  constructor
  · intro h
    have hd : 11 ∣ p ^ (2 * e + 1) - 1 := by
      rw [hsub]
      exact dvd_mul_of_dvd_right h (p - 1)
    exact (dvd_sub_one_iff_mod_eq_one_eleven (by omega : 0 < p ^ (2 * e + 1))).mp hd
  · intro hm
    have hd : 11 ∣ p ^ (2 * e + 1) - 1 :=
      (dvd_sub_one_iff_mod_eq_one_eleven (by omega : 0 < p ^ (2 * e + 1))).mpr hm
    rw [hsub] at hd
    have hprime : Nat.Prime 11 := by norm_num
    rcases (Nat.prime_iff.mp hprime).dvd_mul.mp hd with h | h
    · exact absurd h hnot
    · exact h

lemma geom_order_five_mod_eleven {p e : ℕ}
    (hp : p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 9) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 11 = 0 ↔ e % 5 = 2 := by
  have hp1 : 1 ≤ p := by
    rcases hp with h | h | h | h <;> omega
  have hne : p % 11 ≠ 1 := by
    rcases hp with h | h | h | h <;> omega
  rw [← Nat.dvd_iff_mod_eq_zero, eleven_dvd_sum_iff_pow_mod hp1 hne]
  have h5 : p ^ 5 % 11 = 1 := by
    rcases hp with h | h | h | h <;> rw [Nat.pow_mod, h] <;> norm_num
  have hdecomp : 2 * e + 1 = 5 * (2 * (e / 5)) + (2 * (e % 5) + 1) := by
    have := Nat.div_add_mod e 5
    omega
  rw [pow_mod_period_eleven h5 hdecomp]
  rcases hp with h | h | h | h
  · have hb : p ^ (2 * (e % 5) + 1) % 11 = 3 ^ (2 * (e % 5) + 1) % 11 := by
      rw [Nat.pow_mod, h]
    rw [hb]
    set r := e % 5
    have hr : r < 5 := Nat.mod_lt e (by norm_num)
    interval_cases r <;> norm_num
  · have hb : p ^ (2 * (e % 5) + 1) % 11 = 4 ^ (2 * (e % 5) + 1) % 11 := by
      rw [Nat.pow_mod, h]
    rw [hb]
    set r := e % 5
    have hr : r < 5 := Nat.mod_lt e (by norm_num)
    interval_cases r <;> norm_num
  · have hb : p ^ (2 * (e % 5) + 1) % 11 = 5 ^ (2 * (e % 5) + 1) % 11 := by
      rw [Nat.pow_mod, h]
    rw [hb]
    set r := e % 5
    have hr : r < 5 := Nat.mod_lt e (by norm_num)
    interval_cases r <;> norm_num
  · have hb : p ^ (2 * (e % 5) + 1) % 11 = 9 ^ (2 * (e % 5) + 1) % 11 := by
      rw [Nat.pow_mod, h]
    rw [hb]
    set r := e % 5
    have hr : r < 5 := Nat.mod_lt e (by norm_num)
    interval_cases r <;> norm_num

lemma geom_order_ten_mod_eleven {p e : ℕ}
    (hp : p % 11 = 2 ∨ p % 11 = 6 ∨ p % 11 = 7 ∨ p % 11 = 8) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 11 ≠ 0 := by
  have hp1 : 1 ≤ p := by
    rcases hp with h | h | h | h <;> omega
  have hne : p % 11 ≠ 1 := by
    rcases hp with h | h | h | h <;> omega
  intro hsum0
  have hdvd : 11 ∣ (∑ i ∈ Finset.range (2 * e + 1), p ^ i) :=
    Nat.dvd_iff_mod_eq_zero.mpr hsum0
  have hpow := (eleven_dvd_sum_iff_pow_mod hp1 hne).mp hdvd
  have h10 : p ^ 10 % 11 = 1 := by
    rcases hp with h | h | h | h <;> rw [Nat.pow_mod, h] <;> norm_num
  have hdecomp : 2 * e + 1 = 10 * (e / 5) + (2 * (e % 5) + 1) := by
    have := Nat.div_add_mod e 5
    omega
  rw [pow_mod_period_eleven h10 hdecomp] at hpow
  rcases hp with h | h | h | h
  · have hb : p ^ (2 * (e % 5) + 1) % 11 = 2 ^ (2 * (e % 5) + 1) % 11 := by
      rw [Nat.pow_mod, h]
    rw [hb] at hpow
    set r := e % 5
    have hr : r < 5 := Nat.mod_lt e (by norm_num)
    interval_cases r <;> norm_num at hpow
  · have hb : p ^ (2 * (e % 5) + 1) % 11 = 6 ^ (2 * (e % 5) + 1) % 11 := by
      rw [Nat.pow_mod, h]
    rw [hb] at hpow
    set r := e % 5
    have hr : r < 5 := Nat.mod_lt e (by norm_num)
    interval_cases r <;> norm_num at hpow
  · have hb : p ^ (2 * (e % 5) + 1) % 11 = 7 ^ (2 * (e % 5) + 1) % 11 := by
      rw [Nat.pow_mod, h]
    rw [hb] at hpow
    set r := e % 5
    have hr : r < 5 := Nat.mod_lt e (by norm_num)
    interval_cases r <;> norm_num at hpow
  · have hb : p ^ (2 * (e % 5) + 1) % 11 = 8 ^ (2 * (e % 5) + 1) % 11 := by
      rw [Nat.pow_mod, h]
    rw [hb] at hpow
    set r := e % 5
    have hr : r < 5 := Nat.mod_lt e (by norm_num)
    interval_cases r <;> norm_num at hpow

lemma eleven_dvd_sigma_prime_pow {p e : ℕ} (hp : p.Prime) :
    11 ∣ sigma 1 (p ^ (2 * e)) ↔
      (p % 11 = 1 ∧ e % 11 = 5) ∨
        ((p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 9) ∧ e % 5 = 2) := by
  rw [sigma_one_apply_prime_pow hp, Nat.dvd_iff_mod_eq_zero]
  have hpmod : p % 11 = 0 ∨ p % 11 = 1 ∨ p % 11 = 2 ∨ p % 11 = 3 ∨
      p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 6 ∨ p % 11 = 7 ∨
      p % 11 = 8 ∨ p % 11 = 9 ∨ p % 11 = 10 := by
    have := Nat.mod_lt p (by norm_num : 0 < 11)
    omega
  rcases hpmod with h | h | h | h | h | h | h | h | h | h | h
  · have hz := geom_zero_mod_eleven h (2 * e + 1)
    have hne : 2 * e + 1 ≠ 0 := by omega
    rw [hz, if_neg hne]
    simp [h]
  · rw [geom_one_mod_eleven h (2 * e + 1)]
    have hiff : (2 * e + 1) % 11 = 0 ↔ e % 11 = 5 := by omega
    rw [hiff]
    simp [h]
  · have hz := geom_order_ten_mod_eleven (p := p) (e := e) (Or.inl h)
    simp [h, hz]
  · rw [geom_order_five_mod_eleven (p := p) (e := e) (Or.inl h)]
    simp [h]
  · rw [geom_order_five_mod_eleven (p := p) (e := e) (Or.inr (Or.inl h))]
    simp [h]
  · rw [geom_order_five_mod_eleven (p := p) (e := e) (Or.inr (Or.inr (Or.inl h)))]
    simp [h]
  · have hz := geom_order_ten_mod_eleven (p := p) (e := e) (Or.inr (Or.inl h))
    simp [h, hz]
  · have hz := geom_order_ten_mod_eleven (p := p) (e := e) (Or.inr (Or.inr (Or.inl h)))
    simp [h, hz]
  · have hz := geom_order_ten_mod_eleven (p := p) (e := e) (Or.inr (Or.inr (Or.inr h)))
    simp [h, hz]
  · rw [geom_order_five_mod_eleven (p := p) (e := e) (Or.inr (Or.inr (Or.inr h)))]
    simp [h]
  · have hz := geom_neg_one_mod_eleven h e
    simp [h, hz]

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

lemma eleven_dvd_sigma_sq_iff (m : ℕ) (hm0 : m ≠ 0) :
    (11 ∣ sigma 1 (m ^ 2)) ↔
      ∃ p ∈ m.primeFactors,
        (p % 11 = 1 ∧ m.factorization p % 11 = 5) ∨
          ((p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 9) ∧
            m.factorization p % 5 = 2) := by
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
  have helevenprime : Nat.Prime 11 := by norm_num
  constructor
  · intro hdvd
    have := (Nat.prime_iff.mp helevenprime).dvd_finsetProd_iff
      (S := m.primeFactors)
      (g := fun p => sigma 1 (p ^ (2 * m.factorization p)))
    rw [this] at hdvd
    obtain ⟨p, hp, hdiv⟩ := hdvd
    exact ⟨p, hp, (eleven_dvd_sigma_prime_pow (Nat.prime_of_mem_primeFactors hp)).mp hdiv⟩
  · rintro ⟨p, hp, hcond⟩
    have hdivp : 11 ∣ sigma 1 (p ^ (2 * m.factorization p)) :=
      (eleven_dvd_sigma_prime_pow (p := p) (e := m.factorization p)
        (Nat.prime_of_mem_primeFactors hp)).mpr hcond
    exact dvd_trans hdivp
      (Finset.dvd_prod_of_mem (fun q => sigma 1 (q ^ (2 * m.factorization q))) hp)

lemma eleven_dvd_imp_of_solution {m : ℕ} (hm : Odd m) (h11m : 11 ∣ m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    ∃ p ∈ m.primeFactors,
      (p % 11 = 1 ∧ m.factorization p % 11 = 5) ∨
        ((p % 11 = 3 ∨ p % 11 = 4 ∨ p % 11 = 5 ∨ p % 11 = 9) ∧
          m.factorization p % 5 = 2) := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact absurd hm (by decide)
  have h11sig : 11 ∣ sigma 1 (m ^ 2) := by
    rw [heq, totient_sq, pow_two]
    exact dvd_add (dvd_mul_of_dvd_left h11m m) (dvd_mul_of_dvd_left h11m (Nat.totient m))
  exact (eleven_dvd_sigma_sq_iff m hm0).mp h11sig

end A228947

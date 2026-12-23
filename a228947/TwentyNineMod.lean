import Mathlib

open ArithmeticFunction

namespace A228947

lemma geom_mul_sub_one_twentynine {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (p - 1) * (∑ i ∈ Finset.range n, p ^ i) + 1 = p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ']
    have h1 : (p - 1) * p ^ n + p ^ n = p * p ^ n := by
      calc (p - 1) * p ^ n + p ^ n = (p - 1 + 1) * p ^ n := by ring
        _ = p * p ^ n := by rw [Nat.sub_add_cancel hp]
    omega

lemma dvd_sub_one_iff_mod_eq_one_twentynine {m : ℕ} (hm : 0 < m) :
    (29 ∣ m - 1) ↔ m % 29 = 1 := by
  constructor
  · intro hd
    have h0 : (m - 1) % 29 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hlt : m % 29 < 29 := Nat.mod_lt m (by norm_num)
    omega
  · intro hm1
    apply Nat.dvd_iff_mod_eq_zero.mpr
    have hlt : m % 29 < 29 := Nat.mod_lt m (by norm_num)
    omega

lemma pow_mod_period_twentynine {p d n q r : ℕ} (hd : p ^ d % 29 = 1)
    (hn : n = d * q + r) : p ^ n % 29 = p ^ r % 29 := by
  rw [hn, pow_add, show p ^ (d * q) = (p ^ d) ^ q by rw [← pow_mul]]
  rw [Nat.mul_mod, Nat.pow_mod, hd]
  simp

lemma geom_zero_mod_twentynine {p : ℕ} (hp : p % 29 = 0) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 29 = if n = 0 then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, if_neg (Nat.succ_ne_zero n)]
    by_cases hn : n = 0
    · subst n
      simp
    · have hpow : p ^ n % 29 = 0 := by
        rw [Nat.pow_mod, hp]
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        simp [hnpos.ne']
      rw [if_neg hn, hpow, Nat.add_zero]

lemma geom_one_mod_twentynine {p : ℕ} (hp : p % 29 = 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 29 = n % 29 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp]
    simp only [one_pow]
    omega

lemma twentynine_dvd_sum_iff_pow_mod {p e : ℕ} (hp1 : 1 ≤ p) (hne : p % 29 ≠ 1) :
    (29 ∣ (∑ i ∈ Finset.range (2 * e + 1), p ^ i)) ↔ p ^ (2 * e + 1) % 29 = 1 := by
  have hgeom := geom_mul_sub_one_twentynine hp1 (2 * e + 1)
  have hpos : 1 ≤ p ^ (2 * e + 1) := Nat.one_le_pow _ _ (by omega)
  have hsub : p ^ (2 * e + 1) - 1 = (p - 1) * (∑ i ∈ Finset.range (2 * e + 1), p ^ i) := by
    omega
  have hnot : ¬ 29 ∣ p - 1 := by
    intro hd
    have h0 : (p - 1) % 29 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hlt : p % 29 < 29 := Nat.mod_lt p (by norm_num : 0 < 29)
    omega
  constructor
  · intro h
    have hd : 29 ∣ p ^ (2 * e + 1) - 1 := by
      rw [hsub]
      exact dvd_mul_of_dvd_right h (p - 1)
    exact (dvd_sub_one_iff_mod_eq_one_twentynine (by omega : 0 < p ^ (2 * e + 1))).mp hd
  · intro hm
    have hd : 29 ∣ p ^ (2 * e + 1) - 1 :=
      (dvd_sub_one_iff_mod_eq_one_twentynine (by omega : 0 < p ^ (2 * e + 1))).mpr hm
    rw [hsub] at hd
    have hprime : Nat.Prime 29 := by norm_num
    rcases (Nat.prime_iff.mp hprime).dvd_mul.mp hd with h | h
    · exact absurd h hnot
    · exact h

lemma small_order_seven_mod_twentynine (a r : ℕ)
    (ha : a = 7 ∨ a = 16 ∨ a = 20 ∨ a = 23 ∨ a = 24 ∨ a = 25) (hr : r < 7) :
    a ^ (2 * r + 1) % 29 = 1 ↔ r = 3 := by
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases r <;> norm_num

lemma small_even_order_mod_twentynine (a r : ℕ)
    (ha : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 8 ∨ a = 9 ∨ a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a = 17 ∨ a = 18 ∨ a = 19 ∨ a = 21 ∨ a = 22 ∨ a = 26 ∨ a = 27 ∨ a = 28) (hr : r < 14) :
    a ^ (2 * r + 1) % 29 ≠ 1 := by
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases r <;> norm_num

lemma geom_order_seven_mod_twentynine {p e : ℕ} (hp : p % 29 = 7 ∨ p % 29 = 16 ∨ p % 29 = 20 ∨ p % 29 = 23 ∨ p % 29 = 24 ∨ p % 29 = 25) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 29 = 0 ↔ e % 7 = 3 := by
  have hp1 : 1 ≤ p := by
    by_contra h
    have hp0 : p = 0 := by omega
    subst hp0
    simp at hp
  have hne : p % 29 ≠ 1 := by
    intro h1
    rcases hp with h | h | h | h | h | h <;> omega
  rw [← Nat.dvd_iff_mod_eq_zero, twentynine_dvd_sum_iff_pow_mod hp1 hne]
  have h7 : p ^ 7 % 29 = 1 := by
    rcases hp with h | h | h | h | h | h <;> rw [Nat.pow_mod, h] <;> norm_num
  have hdecomp : 2 * e + 1 = 7 * (2 * (e / 7)) + (2 * (e % 7) + 1) := by
    have := Nat.div_add_mod e 7
    omega
  rw [pow_mod_period_twentynine h7 hdecomp]
  have hb : p ^ (2 * (e % 7) + 1) % 29 = (p % 29) ^ (2 * (e % 7) + 1) % 29 := by rw [Nat.pow_mod]
  rw [hb]
  exact small_order_seven_mod_twentynine (p % 29) (e % 7) hp (Nat.mod_lt e (by norm_num))

lemma geom_even_order_mod_twentynine {p e : ℕ} (hp : p % 29 = 2 ∨ p % 29 = 3 ∨ p % 29 = 4 ∨ p % 29 = 5 ∨ p % 29 = 6 ∨ p % 29 = 8 ∨ p % 29 = 9 ∨ p % 29 = 10 ∨ p % 29 = 11 ∨ p % 29 = 12 ∨ p % 29 = 13 ∨ p % 29 = 14 ∨ p % 29 = 15 ∨ p % 29 = 17 ∨ p % 29 = 18 ∨ p % 29 = 19 ∨ p % 29 = 21 ∨ p % 29 = 22 ∨ p % 29 = 26 ∨ p % 29 = 27 ∨ p % 29 = 28) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 29 ≠ 0 := by
  have hp1 : 1 ≤ p := by
    by_contra h
    have hp0 : p = 0 := by omega
    subst hp0
    simp at hp
  have hne : p % 29 ≠ 1 := by
    intro h1
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> omega
  intro hsum0
  have hdvd : 29 ∣ (∑ i ∈ Finset.range (2 * e + 1), p ^ i) :=
    Nat.dvd_iff_mod_eq_zero.mpr hsum0
  have hpow := (twentynine_dvd_sum_iff_pow_mod hp1 hne).mp hdvd
  have h28 : p ^ 28 % 29 = 1 := by
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [Nat.pow_mod, h] <;> norm_num
  have hdecomp : 2 * e + 1 = 28 * (e / 14) + (2 * (e % 14) + 1) := by
    have := Nat.div_add_mod e 14
    omega
  rw [pow_mod_period_twentynine h28 hdecomp] at hpow
  have hb : p ^ (2 * (e % 14) + 1) % 29 = (p % 29) ^ (2 * (e % 14) + 1) % 29 := by rw [Nat.pow_mod]
  rw [hb] at hpow
  exact small_even_order_mod_twentynine (p % 29) (e % 14) hp (Nat.mod_lt e (by norm_num)) hpow

lemma twentynine_dvd_sigma_prime_pow {p e : ℕ} (hp : p.Prime) :
    29 ∣ sigma 1 (p ^ (2 * e)) ↔
      (p % 29 = 1 ∧ e % 29 = 14) ∨
      ((p % 29 = 7 ∨ p % 29 = 16 ∨ p % 29 = 20 ∨ p % 29 = 23 ∨ p % 29 = 24 ∨ p % 29 = 25) ∧ e % 7 = 3) := by
  rw [sigma_one_apply_prime_pow hp, Nat.dvd_iff_mod_eq_zero]
  have hpmod : p % 29 = 0 ∨ p % 29 = 1 ∨ p % 29 = 2 ∨ p % 29 = 3 ∨ p % 29 = 4 ∨ p % 29 = 5 ∨ p % 29 = 6 ∨ p % 29 = 7 ∨ p % 29 = 8 ∨ p % 29 = 9 ∨ p % 29 = 10 ∨ p % 29 = 11 ∨ p % 29 = 12 ∨ p % 29 = 13 ∨ p % 29 = 14 ∨ p % 29 = 15 ∨ p % 29 = 16 ∨ p % 29 = 17 ∨ p % 29 = 18 ∨ p % 29 = 19 ∨ p % 29 = 20 ∨ p % 29 = 21 ∨ p % 29 = 22 ∨ p % 29 = 23 ∨ p % 29 = 24 ∨ p % 29 = 25 ∨ p % 29 = 26 ∨ p % 29 = 27 ∨ p % 29 = 28 := by
    have := Nat.mod_lt p (by norm_num : 0 < 29)
    omega

  rcases hpmod with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h

  · have hz := geom_zero_mod_twentynine h (2 * e + 1)
    have hne : 2 * e + 1 ≠ 0 := by omega
    rw [hz, if_neg hne]
    simp [h]
  · rw [geom_one_mod_twentynine h (2 * e + 1)]
    have hiff : (2 * e + 1) % 29 = 0 ↔ e % 29 = 14 := by omega
    rw [hiff]
    simp [h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inl h)
    simp [hz, h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inl h))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inl h)))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inl h))))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    simp [hz, h]
  · have hz := geom_order_seven_mod_twentynine (p := p) (e := e) (Or.inl h)
    rw [hz]
    simp [h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))
    simp [hz, h]
  · have hz := geom_order_seven_mod_twentynine (p := p) (e := e) (Or.inr (Or.inl h))
    rw [hz]
    simp [h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))
    simp [hz, h]
  · have hz := geom_order_seven_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inl h)))
    rw [hz]
    simp [h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))
    simp [hz, h]
  · have hz := geom_order_seven_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inl h))))
    rw [hz]
    simp [h]
  · have hz := geom_order_seven_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    rw [hz]
    simp [h]
  · have hz := geom_order_seven_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    rw [hz]
    simp [h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))))))))))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))))))))))
    simp [hz, h]
  · have hz := geom_even_order_mod_twentynine (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))))))))))))))
    simp [hz, h]

lemma twentynine_dvd_sigma_sq_iff (m : ℕ) (hm0 : m ≠ 0) :
    (29 ∣ sigma 1 (m ^ 2)) ↔
      ∃ p ∈ m.primeFactors,
        (p % 29 = 1 ∧ m.factorization p % 29 = 14) ∨
        ((p % 29 = 7 ∨ p % 29 = 16 ∨ p % 29 = 20 ∨ p % 29 = 23 ∨ p % 29 = 24 ∨ p % 29 = 25) ∧ m.factorization p % 7 = 3) := by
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
  have hprime29 : Nat.Prime 29 := by norm_num
  constructor
  · intro hdvd
    have := (Nat.prime_iff.mp hprime29).dvd_finsetProd_iff
      (S := m.primeFactors)
      (g := fun p => sigma 1 (p ^ (2 * m.factorization p)))
    rw [this] at hdvd
    obtain ⟨p, hp, hdiv⟩ := hdvd
    exact ⟨p, hp, (twentynine_dvd_sigma_prime_pow (Nat.prime_of_mem_primeFactors hp)).mp hdiv⟩
  · rintro ⟨p, hp, hcond⟩
    have hdivp : 29 ∣ sigma 1 (p ^ (2 * m.factorization p)) :=
      (twentynine_dvd_sigma_prime_pow (p := p) (e := m.factorization p)
        (Nat.prime_of_mem_primeFactors hp)).mpr hcond
    exact dvd_trans hdivp
      (Finset.dvd_prod_of_mem (fun q => sigma 1 (q ^ (2 * m.factorization q))) hp)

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

lemma twentynine_dvd_imp_of_solution {m : ℕ} (hm : Odd m) (h29m : 29 ∣ m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    ∃ p ∈ m.primeFactors,
      (p % 29 = 1 ∧ m.factorization p % 29 = 14) ∨
      ((p % 29 = 7 ∨ p % 29 = 16 ∨ p % 29 = 20 ∨ p % 29 = 23 ∨ p % 29 = 24 ∨ p % 29 = 25) ∧ m.factorization p % 7 = 3) := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact absurd hm (by decide)
  have h29sig : 29 ∣ sigma 1 (m ^ 2) := by
    rw [heq, totient_sq, pow_two]
    exact dvd_add (dvd_mul_of_dvd_left h29m m) (dvd_mul_of_dvd_left h29m (Nat.totient m))
  exact (twentynine_dvd_sigma_sq_iff m hm0).mp h29sig

end A228947

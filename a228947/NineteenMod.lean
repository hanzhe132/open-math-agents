import Mathlib

open ArithmeticFunction

namespace A228947

lemma geom_mul_sub_one_nineteen {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (p - 1) * (∑ i ∈ Finset.range n, p ^ i) + 1 = p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ']
    have h1 : (p - 1) * p ^ n + p ^ n = p * p ^ n := by
      calc (p - 1) * p ^ n + p ^ n = (p - 1 + 1) * p ^ n := by ring
        _ = p * p ^ n := by rw [Nat.sub_add_cancel hp]
    omega

lemma dvd_sub_one_iff_mod_eq_one_nineteen {m : ℕ} (hm : 0 < m) :
    (19 ∣ m - 1) ↔ m % 19 = 1 := by
  constructor
  · intro hd
    have h0 : (m - 1) % 19 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hlt : m % 19 < 19 := Nat.mod_lt m (by norm_num)
    omega
  · intro hm1
    apply Nat.dvd_iff_mod_eq_zero.mpr
    have hlt : m % 19 < 19 := Nat.mod_lt m (by norm_num)
    omega

lemma pow_mod_period_nineteen {p d n q r : ℕ} (hd : p ^ d % 19 = 1)
    (hn : n = d * q + r) : p ^ n % 19 = p ^ r % 19 := by
  rw [hn, pow_add, show p ^ (d * q) = (p ^ d) ^ q by rw [← pow_mul]]
  rw [Nat.mul_mod, Nat.pow_mod, hd]
  simp

lemma geom_zero_mod_nineteen {p : ℕ} (hp : p % 19 = 0) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 19 = if n = 0 then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, if_neg (Nat.succ_ne_zero n)]
    by_cases hn : n = 0
    · subst n
      simp
    · have hpow : p ^ n % 19 = 0 := by
        rw [Nat.pow_mod, hp]
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        simp [hnpos.ne']
      rw [if_neg hn, hpow, Nat.add_zero]

lemma geom_one_mod_nineteen {p : ℕ} (hp : p % 19 = 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 19 = n % 19 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp]
    simp only [one_pow]
    omega

lemma nineteen_dvd_sum_iff_pow_mod {p e : ℕ} (hp1 : 1 ≤ p) (hne : p % 19 ≠ 1) :
    (19 ∣ (∑ i ∈ Finset.range (2 * e + 1), p ^ i)) ↔ p ^ (2 * e + 1) % 19 = 1 := by
  have hgeom := geom_mul_sub_one_nineteen hp1 (2 * e + 1)
  have hpos : 1 ≤ p ^ (2 * e + 1) := Nat.one_le_pow _ _ (by omega)
  have hsub : p ^ (2 * e + 1) - 1 = (p - 1) * (∑ i ∈ Finset.range (2 * e + 1), p ^ i) := by
    omega
  have hnot : ¬ 19 ∣ p - 1 := by
    intro hd
    have h0 : (p - 1) % 19 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hlt : p % 19 < 19 := Nat.mod_lt p (by norm_num : 0 < 19)
    omega
  constructor
  · intro h
    have hd : 19 ∣ p ^ (2 * e + 1) - 1 := by
      rw [hsub]
      exact dvd_mul_of_dvd_right h (p - 1)
    exact (dvd_sub_one_iff_mod_eq_one_nineteen (by omega : 0 < p ^ (2 * e + 1))).mp hd
  · intro hm
    have hd : 19 ∣ p ^ (2 * e + 1) - 1 :=
      (dvd_sub_one_iff_mod_eq_one_nineteen (by omega : 0 < p ^ (2 * e + 1))).mpr hm
    rw [hsub] at hd
    have hprime : Nat.Prime 19 := by norm_num
    rcases (Nat.prime_iff.mp hprime).dvd_mul.mp hd with h | h
    · exact absurd h hnot
    · exact h

lemma small_order_three_mod_nineteen (a r : ℕ) (ha : a = 7 ∨ a = 11) (hr : r < 3) :
    a ^ (2 * r + 1) % 19 = 1 ↔ r = 1 := by
  rcases ha with rfl | rfl <;> interval_cases r <;> norm_num

lemma small_order_nine_mod_nineteen (a r : ℕ)
    (ha : a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 9 ∨ a = 16 ∨ a = 17) (hr : r < 9) :
    a ^ (2 * r + 1) % 19 = 1 ↔ r = 4 := by
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases r <;> norm_num

lemma small_even_order_mod_nineteen (a r : ℕ)
    (ha : a = 2 ∨ a = 3 ∨ a = 8 ∨ a = 10 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a = 18)
    (hr : r < 9) : a ^ (2 * r + 1) % 19 ≠ 1 := by
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases r <;> norm_num

lemma geom_order_three_mod_nineteen {p e : ℕ} (hp : p % 19 = 7 ∨ p % 19 = 11) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 19 = 0 ↔ e % 3 = 1 := by
  have hp1 : 1 ≤ p := by rcases hp with h | h <;> omega
  have hne : p % 19 ≠ 1 := by rcases hp with h | h <;> omega
  rw [← Nat.dvd_iff_mod_eq_zero, nineteen_dvd_sum_iff_pow_mod hp1 hne]
  have h3 : p ^ 3 % 19 = 1 := by
    rcases hp with h | h <;> rw [Nat.pow_mod, h] <;> norm_num
  have hdecomp : 2 * e + 1 = 3 * (2 * (e / 3)) + (2 * (e % 3) + 1) := by
    have := Nat.div_add_mod e 3
    omega
  rw [pow_mod_period_nineteen h3 hdecomp]
  have hb : p ^ (2 * (e % 3) + 1) % 19 = (p % 19) ^ (2 * (e % 3) + 1) % 19 := by rw [Nat.pow_mod]
  rw [hb]
  rcases hp with h | h
  · rw [h]; exact small_order_three_mod_nineteen 7 (e % 3) (Or.inl rfl) (Nat.mod_lt e (by norm_num))
  · rw [h]; exact small_order_three_mod_nineteen 11 (e % 3) (Or.inr rfl) (Nat.mod_lt e (by norm_num))

lemma geom_order_nine_mod_nineteen {p e : ℕ}
    (hp : p % 19 = 4 ∨ p % 19 = 5 ∨ p % 19 = 6 ∨ p % 19 = 9 ∨ p % 19 = 16 ∨ p % 19 = 17) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 19 = 0 ↔ e % 9 = 4 := by
  have hp1 : 1 ≤ p := by rcases hp with h | h | h | h | h | h <;> omega
  have hne : p % 19 ≠ 1 := by rcases hp with h | h | h | h | h | h <;> omega
  rw [← Nat.dvd_iff_mod_eq_zero, nineteen_dvd_sum_iff_pow_mod hp1 hne]
  have h9 : p ^ 9 % 19 = 1 := by
    rcases hp with h | h | h | h | h | h <;> rw [Nat.pow_mod, h] <;> norm_num
  have hdecomp : 2 * e + 1 = 9 * (2 * (e / 9)) + (2 * (e % 9) + 1) := by
    have := Nat.div_add_mod e 9
    omega
  rw [pow_mod_period_nineteen h9 hdecomp]
  have hb : p ^ (2 * (e % 9) + 1) % 19 = (p % 19) ^ (2 * (e % 9) + 1) % 19 := by rw [Nat.pow_mod]
  rw [hb]
  rcases hp with h | h | h | h | h | h
  · rw [h]; exact small_order_nine_mod_nineteen 4 (e % 9) (Or.inl rfl) (Nat.mod_lt e (by norm_num))
  · rw [h]; exact small_order_nine_mod_nineteen 5 (e % 9) (Or.inr (Or.inl rfl)) (Nat.mod_lt e (by norm_num))
  · rw [h]; exact small_order_nine_mod_nineteen 6 (e % 9) (Or.inr (Or.inr (Or.inl rfl))) (Nat.mod_lt e (by norm_num))
  · rw [h]; exact small_order_nine_mod_nineteen 9 (e % 9) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Nat.mod_lt e (by norm_num))
  · rw [h]; exact small_order_nine_mod_nineteen 16 (e % 9) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (Nat.mod_lt e (by norm_num))
  · rw [h]; exact small_order_nine_mod_nineteen 17 (e % 9) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (Nat.mod_lt e (by norm_num))

lemma geom_even_order_mod_nineteen {p e : ℕ}
    (hp : p % 19 = 2 ∨ p % 19 = 3 ∨ p % 19 = 8 ∨ p % 19 = 10 ∨ p % 19 = 12 ∨
      p % 19 = 13 ∨ p % 19 = 14 ∨ p % 19 = 15 ∨ p % 19 = 18) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 19 ≠ 0 := by
  have hp1 : 1 ≤ p := by rcases hp with h | h | h | h | h | h | h | h | h <;> omega
  have hne : p % 19 ≠ 1 := by rcases hp with h | h | h | h | h | h | h | h | h <;> omega
  intro hsum0
  have hdvd : 19 ∣ (∑ i ∈ Finset.range (2 * e + 1), p ^ i) :=
    Nat.dvd_iff_mod_eq_zero.mpr hsum0
  have hpow := (nineteen_dvd_sum_iff_pow_mod hp1 hne).mp hdvd
  have h18 : p ^ 18 % 19 = 1 := by
    rcases hp with h | h | h | h | h | h | h | h | h <;> rw [Nat.pow_mod, h] <;> norm_num
  have hdecomp : 2 * e + 1 = 18 * (e / 9) + (2 * (e % 9) + 1) := by
    have := Nat.div_add_mod e 9
    omega
  rw [pow_mod_period_nineteen h18 hdecomp] at hpow
  have hb : p ^ (2 * (e % 9) + 1) % 19 = (p % 19) ^ (2 * (e % 9) + 1) % 19 := by rw [Nat.pow_mod]
  rw [hb] at hpow
  have hsmall : (p % 19) ^ (2 * (e % 9) + 1) % 19 ≠ 1 := by
    rcases hp with h | h | h | h | h | h | h | h | h
    · rw [h]; exact small_even_order_mod_nineteen 2 (e % 9) (Or.inl rfl) (Nat.mod_lt e (by norm_num))
    · rw [h]; exact small_even_order_mod_nineteen 3 (e % 9) (Or.inr (Or.inl rfl)) (Nat.mod_lt e (by norm_num))
    · rw [h]; exact small_even_order_mod_nineteen 8 (e % 9) (Or.inr (Or.inr (Or.inl rfl))) (Nat.mod_lt e (by norm_num))
    · rw [h]; exact small_even_order_mod_nineteen 10 (e % 9) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (Nat.mod_lt e (by norm_num))
    · rw [h]; exact small_even_order_mod_nineteen 12 (e % 9) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) (Nat.mod_lt e (by norm_num))
    · rw [h]; exact small_even_order_mod_nineteen 13 (e % 9) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) (Nat.mod_lt e (by norm_num))
    · rw [h]; exact small_even_order_mod_nineteen 14 (e % 9) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) (Nat.mod_lt e (by norm_num))
    · rw [h]; exact small_even_order_mod_nineteen 15 (e % 9) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) (Nat.mod_lt e (by norm_num))
    · rw [h]; exact small_even_order_mod_nineteen 18 (e % 9) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))) (Nat.mod_lt e (by norm_num))
  exact hsmall hpow




lemma nineteen_dvd_sigma_prime_pow {p e : ℕ} (hp : p.Prime) :
    19 ∣ sigma 1 (p ^ (2 * e)) ↔
      (p % 19 = 1 ∧ e % 19 = 9) ∨
      ((p % 19 = 7 ∨ p % 19 = 11) ∧ e % 3 = 1) ∨
      ((p % 19 = 4 ∨ p % 19 = 5 ∨ p % 19 = 6 ∨ p % 19 = 9 ∨
        p % 19 = 16 ∨ p % 19 = 17) ∧ e % 9 = 4) := by
  rw [sigma_one_apply_prime_pow hp, Nat.dvd_iff_mod_eq_zero]
  have hpmod : p % 19 = 0 ∨ p % 19 = 1 ∨
      p % 19 = 2 ∨ p % 19 = 3 ∨ p % 19 = 4 ∨ p % 19 = 5 ∨ p % 19 = 6 ∨
      p % 19 = 7 ∨ p % 19 = 8 ∨ p % 19 = 9 ∨ p % 19 = 10 ∨ p % 19 = 11 ∨
      p % 19 = 12 ∨ p % 19 = 13 ∨ p % 19 = 14 ∨ p % 19 = 15 ∨ p % 19 = 16 ∨
      p % 19 = 17 ∨ p % 19 = 18 := by
    have := Nat.mod_lt p (by norm_num : 0 < 19)
    omega
  rcases hpmod with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have hz := geom_zero_mod_nineteen h (2 * e + 1)
    have hne : 2 * e + 1 ≠ 0 := by omega
    rw [hz, if_neg hne]
    simp [h]
  · rw [geom_one_mod_nineteen h (2 * e + 1)]
    have hiff : (2 * e + 1) % 19 = 0 ↔ e % 19 = 9 := by omega
    rw [hiff]
    simp [h]
  · have hz := geom_even_order_mod_nineteen (p := p) (e := e) (Or.inl h)
    simp [hz, h]
  · have hz := geom_even_order_mod_nineteen (p := p) (e := e) (Or.inr (Or.inl h))
    simp [hz, h]
  · have hz := geom_order_nine_mod_nineteen (p := p) (e := e) (Or.inl h)
    rw [hz]
    simp [h]
  · have hz := geom_order_nine_mod_nineteen (p := p) (e := e) (Or.inr (Or.inl h))
    rw [hz]
    simp [h]
  · have hz := geom_order_nine_mod_nineteen (p := p) (e := e) (Or.inr (Or.inr (Or.inl h)))
    rw [hz]
    simp [h]
  · have hz := geom_order_three_mod_nineteen (p := p) (e := e) (Or.inl h)
    rw [hz]
    simp [h]
  · have hz := geom_even_order_mod_nineteen (p := p) (e := e) (Or.inr (Or.inr (Or.inl h)))
    simp [hz, h]
  · have hz := geom_order_nine_mod_nineteen (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inl h))))
    rw [hz]
    simp [h]
  · have hz := geom_even_order_mod_nineteen (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inl h))))
    simp [hz, h]
  · have hz := geom_order_three_mod_nineteen (p := p) (e := e) (Or.inr h)
    rw [hz]
    simp [h]
  · have hz := geom_even_order_mod_nineteen (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    simp [hz, h]
  · have hz := geom_even_order_mod_nineteen (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    simp [hz, h]
  · have hz := geom_even_order_mod_nineteen (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    simp [hz, h]
  · have hz := geom_even_order_mod_nineteen (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
    simp [hz, h]
  · have hz := geom_order_nine_mod_nineteen (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    rw [hz]
    simp [h]
  · have hz := geom_order_nine_mod_nineteen (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    rw [hz]
    simp [h]
  · have hz := geom_even_order_mod_nineteen (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
    simp [hz, h]

lemma nineteen_dvd_sigma_sq_iff (m : ℕ) (hm0 : m ≠ 0) :
    (19 ∣ sigma 1 (m ^ 2)) ↔
      ∃ p ∈ m.primeFactors,
        (p % 19 = 1 ∧ m.factorization p % 19 = 9) ∨
        ((p % 19 = 7 ∨ p % 19 = 11) ∧ m.factorization p % 3 = 1) ∨
        ((p % 19 = 4 ∨ p % 19 = 5 ∨ p % 19 = 6 ∨ p % 19 = 9 ∨
          p % 19 = 16 ∨ p % 19 = 17) ∧ m.factorization p % 9 = 4) := by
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
  have hprime19 : Nat.Prime 19 := by norm_num
  constructor
  · intro hdvd
    have := (Nat.prime_iff.mp hprime19).dvd_finsetProd_iff
      (S := m.primeFactors)
      (g := fun p => sigma 1 (p ^ (2 * m.factorization p)))
    rw [this] at hdvd
    obtain ⟨p, hp, hdiv⟩ := hdvd
    exact ⟨p, hp, (nineteen_dvd_sigma_prime_pow (Nat.prime_of_mem_primeFactors hp)).mp hdiv⟩
  · rintro ⟨p, hp, hcond⟩
    have hdivp : 19 ∣ sigma 1 (p ^ (2 * m.factorization p)) :=
      (nineteen_dvd_sigma_prime_pow (p := p) (e := m.factorization p)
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
lemma nineteen_dvd_imp_of_solution {m : ℕ} (hm : Odd m) (h19m : 19 ∣ m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    ∃ p ∈ m.primeFactors,
      (p % 19 = 1 ∧ m.factorization p % 19 = 9) ∨
      ((p % 19 = 7 ∨ p % 19 = 11) ∧ m.factorization p % 3 = 1) ∨
      ((p % 19 = 4 ∨ p % 19 = 5 ∨ p % 19 = 6 ∨ p % 19 = 9 ∨
        p % 19 = 16 ∨ p % 19 = 17) ∧ m.factorization p % 9 = 4) := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact absurd hm (by decide)
  have h19sig : 19 ∣ sigma 1 (m ^ 2) := by
    rw [heq, totient_sq, pow_two]
    exact dvd_add (dvd_mul_of_dvd_left h19m m) (dvd_mul_of_dvd_left h19m (Nat.totient m))
  exact (nineteen_dvd_sigma_sq_iff m hm0).mp h19sig

end A228947



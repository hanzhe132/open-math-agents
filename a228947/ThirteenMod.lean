import Mathlib

open ArithmeticFunction

namespace A228947

lemma geom_mul_sub_one_thirteen {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (p - 1) * (∑ i ∈ Finset.range n, p ^ i) + 1 = p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ']
    have h1 : (p - 1) * p ^ n + p ^ n = p * p ^ n := by
      calc (p - 1) * p ^ n + p ^ n = (p - 1 + 1) * p ^ n := by ring
        _ = p * p ^ n := by rw [Nat.sub_add_cancel hp]
    omega

lemma dvd_sub_one_iff_mod_eq_one_thirteen {m : ℕ} (hm : 0 < m) :
    (13 ∣ m - 1) ↔ m % 13 = 1 := by
  constructor
  · intro hd
    have h0 : (m - 1) % 13 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hlt : m % 13 < 13 := Nat.mod_lt m (by norm_num)
    omega
  · intro hm1
    apply Nat.dvd_iff_mod_eq_zero.mpr
    have hlt : m % 13 < 13 := Nat.mod_lt m (by norm_num)
    omega

lemma pow_mod_period_thirteen {p d n q r : ℕ} (hd : p ^ d % 13 = 1)
    (hn : n = d * q + r) : p ^ n % 13 = p ^ r % 13 := by
  rw [hn, pow_add, show p ^ (d * q) = (p ^ d) ^ q by rw [← pow_mul]]
  rw [Nat.mul_mod, Nat.pow_mod, hd]
  simp

lemma geom_zero_mod_thirteen {p : ℕ} (hp : p % 13 = 0) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 13 = if n = 0 then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, if_neg (Nat.succ_ne_zero n)]
    by_cases hn : n = 0
    · subst n
      simp
    · have hpow : p ^ n % 13 = 0 := by
        rw [Nat.pow_mod, hp]
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        simp [hnpos.ne']
      rw [if_neg hn, hpow, Nat.add_zero]

lemma geom_one_mod_thirteen {p : ℕ} (hp : p % 13 = 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 13 = n % 13 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp]
    simp only [one_pow]
    omega

lemma thirteen_dvd_sum_iff_pow_mod {p e : ℕ} (hp1 : 1 ≤ p) (hne : p % 13 ≠ 1) :
    (13 ∣ (∑ i ∈ Finset.range (2 * e + 1), p ^ i)) ↔ p ^ (2 * e + 1) % 13 = 1 := by
  have hgeom := geom_mul_sub_one_thirteen hp1 (2 * e + 1)
  have hpos : 1 ≤ p ^ (2 * e + 1) := Nat.one_le_pow _ _ (by omega)
  have hsub : p ^ (2 * e + 1) - 1 = (p - 1) * (∑ i ∈ Finset.range (2 * e + 1), p ^ i) := by
    omega
  have hnot : ¬ 13 ∣ p - 1 := by
    intro hd
    have h0 : (p - 1) % 13 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
    have hlt : p % 13 < 13 := Nat.mod_lt p (by norm_num : 0 < 13)
    omega
  constructor
  · intro h
    have hd : 13 ∣ p ^ (2 * e + 1) - 1 := by
      rw [hsub]
      exact dvd_mul_of_dvd_right h (p - 1)
    exact (dvd_sub_one_iff_mod_eq_one_thirteen (by omega : 0 < p ^ (2 * e + 1))).mp hd
  · intro hm
    have hd : 13 ∣ p ^ (2 * e + 1) - 1 :=
      (dvd_sub_one_iff_mod_eq_one_thirteen (by omega : 0 < p ^ (2 * e + 1))).mpr hm
    rw [hsub] at hd
    have hprime : Nat.Prime 13 := by norm_num
    rcases (Nat.prime_iff.mp hprime).dvd_mul.mp hd with h | h
    · exact absurd h hnot
    · exact h

lemma small_order_three_mod_thirteen (a r : ℕ) (ha : a = 3 ∨ a = 9) (hr : r < 3) :
    a ^ (2 * r + 1) % 13 = 1 ↔ r = 1 := by
  rcases ha with rfl | rfl <;> interval_cases r <;> norm_num

lemma geom_order_three_mod_thirteen {p e : ℕ} (hp : p % 13 = 3 ∨ p % 13 = 9) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 13 = 0 ↔ e % 3 = 1 := by
  have hp1 : 1 ≤ p := by rcases hp with h | h <;> omega
  have hne : p % 13 ≠ 1 := by rcases hp with h | h <;> omega
  rw [← Nat.dvd_iff_mod_eq_zero, thirteen_dvd_sum_iff_pow_mod hp1 hne]
  have h3 : p ^ 3 % 13 = 1 := by
    rcases hp with h | h <;> rw [Nat.pow_mod, h] <;> norm_num
  have hdecomp : 2 * e + 1 = 3 * (2 * (e / 3)) + (2 * (e % 3) + 1) := by
    have := Nat.div_add_mod e 3
    omega
  rw [pow_mod_period_thirteen h3 hdecomp]
  have hb : p ^ (2 * (e % 3) + 1) % 13 =
      (p % 13) ^ (2 * (e % 3) + 1) % 13 := by rw [Nat.pow_mod]
  rw [hb]
  rcases hp with h | h
  · rw [h]
    exact small_order_three_mod_thirteen 3 (e % 3) (Or.inl rfl) (Nat.mod_lt e (by norm_num))
  · rw [h]
    exact small_order_three_mod_thirteen 9 (e % 3) (Or.inr rfl) (Nat.mod_lt e (by norm_num))

lemma small_odd_mod_thirteen (a r : ℕ)
    (ha : a = 2 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 10 ∨ a = 11 ∨ a = 12)
    (hr : r < 6) : a ^ (2 * r + 1) % 13 ≠ 1 := by
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases r <;> norm_num

lemma geom_even_order_mod_thirteen {p e : ℕ}
    (hp : p % 13 = 2 ∨ p % 13 = 4 ∨ p % 13 = 5 ∨ p % 13 = 6 ∨ p % 13 = 7 ∨
      p % 13 = 8 ∨ p % 13 = 10 ∨ p % 13 = 11 ∨ p % 13 = 12) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 13 ≠ 0 := by
  have hp1 : 1 ≤ p := by
    rcases hp with h | h | h | h | h | h | h | h | h <;> omega
  have hne : p % 13 ≠ 1 := by
    rcases hp with h | h | h | h | h | h | h | h | h <;> omega
  intro hsum0
  have hdvd : 13 ∣ (∑ i ∈ Finset.range (2 * e + 1), p ^ i) :=
    Nat.dvd_iff_mod_eq_zero.mpr hsum0
  have hpow := (thirteen_dvd_sum_iff_pow_mod hp1 hne).mp hdvd
  have h12 : p ^ 12 % 13 = 1 := by
    rcases hp with h | h | h | h | h | h | h | h | h <;> rw [Nat.pow_mod, h] <;> norm_num
  have hdecomp : 2 * e + 1 = 12 * (e / 6) + (2 * (e % 6) + 1) := by
    have := Nat.div_add_mod e 6
    omega
  rw [pow_mod_period_thirteen h12 hdecomp] at hpow
  have hb : p ^ (2 * (e % 6) + 1) % 13 =
      (p % 13) ^ (2 * (e % 6) + 1) % 13 := by rw [Nat.pow_mod]
  rw [hb] at hpow
  have hsmall : (p % 13) ^ (2 * (e % 6) + 1) % 13 ≠ 1 := by
    apply small_odd_mod_thirteen (p % 13) (e % 6)
    · rcases hp with h | h | h | h | h | h | h | h | h <;> simp [h]
    · exact Nat.mod_lt e (by norm_num)
  exact hsmall hpow

lemma thirteen_dvd_sigma_prime_pow {p e : ℕ} (hp : p.Prime) :
    13 ∣ sigma 1 (p ^ (2 * e)) ↔
      (p % 13 = 1 ∧ e % 13 = 6) ∨
        ((p % 13 = 3 ∨ p % 13 = 9) ∧ e % 3 = 1) := by
  rw [sigma_one_apply_prime_pow hp, Nat.dvd_iff_mod_eq_zero]
  have hpmod : p % 13 = 0 ∨ p % 13 = 1 ∨ p % 13 = 2 ∨ p % 13 = 3 ∨
      p % 13 = 4 ∨ p % 13 = 5 ∨ p % 13 = 6 ∨ p % 13 = 7 ∨
      p % 13 = 8 ∨ p % 13 = 9 ∨ p % 13 = 10 ∨ p % 13 = 11 ∨
      p % 13 = 12 := by
    have := Nat.mod_lt p (by norm_num : 0 < 13)
    omega
  rcases hpmod with h | h | h | h | h | h | h | h | h | h | h | h | h
  · have hz := geom_zero_mod_thirteen h (2 * e + 1)
    have hne : 2 * e + 1 ≠ 0 := by omega
    rw [hz, if_neg hne]
    simp [h]
  · rw [geom_one_mod_thirteen h (2 * e + 1)]
    have hiff : (2 * e + 1) % 13 = 0 ↔ e % 13 = 6 := by omega
    rw [hiff]
    simp [h]
  · have hz := geom_even_order_mod_thirteen (p := p) (e := e) (Or.inl h)
    simp [h, hz]
  · rw [geom_order_three_mod_thirteen (p := p) (e := e) (Or.inl h)]
    simp [h]
  · have hz := geom_even_order_mod_thirteen (p := p) (e := e) (Or.inr (Or.inl h))
    simp [h, hz]
  · have hz := geom_even_order_mod_thirteen (p := p) (e := e) (Or.inr (Or.inr (Or.inl h)))
    simp [h, hz]
  · have hz := geom_even_order_mod_thirteen (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inl h))))
    simp [h, hz]
  · have hz := geom_even_order_mod_thirteen (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    simp [h, hz]
  · have hz := geom_even_order_mod_thirteen (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    simp [h, hz]
  · rw [geom_order_three_mod_thirteen (p := p) (e := e) (Or.inr h)]
    simp [h]
  · have hz := geom_even_order_mod_thirteen (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    simp [h, hz]
  · have hz := geom_even_order_mod_thirteen (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
    simp [h, hz]
  · have hz := geom_even_order_mod_thirteen (p := p) (e := e) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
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

lemma thirteen_dvd_sigma_sq_iff (m : ℕ) (hm0 : m ≠ 0) :
    (13 ∣ sigma 1 (m ^ 2)) ↔
      ∃ p ∈ m.primeFactors,
        (p % 13 = 1 ∧ m.factorization p % 13 = 6) ∨
          ((p % 13 = 3 ∨ p % 13 = 9) ∧ m.factorization p % 3 = 1) := by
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
  have hthirteenprime : Nat.Prime 13 := by norm_num
  constructor
  · intro hdvd
    have := (Nat.prime_iff.mp hthirteenprime).dvd_finsetProd_iff
      (S := m.primeFactors)
      (g := fun p => sigma 1 (p ^ (2 * m.factorization p)))
    rw [this] at hdvd
    obtain ⟨p, hp, hdiv⟩ := hdvd
    exact ⟨p, hp, (thirteen_dvd_sigma_prime_pow (Nat.prime_of_mem_primeFactors hp)).mp hdiv⟩
  · rintro ⟨p, hp, hcond⟩
    have hdivp : 13 ∣ sigma 1 (p ^ (2 * m.factorization p)) :=
      (thirteen_dvd_sigma_prime_pow (p := p) (e := m.factorization p)
        (Nat.prime_of_mem_primeFactors hp)).mpr hcond
    exact dvd_trans hdivp
      (Finset.dvd_prod_of_mem (fun q => sigma 1 (q ^ (2 * m.factorization q))) hp)

lemma thirteen_dvd_imp_of_solution {m : ℕ} (hm : Odd m) (h13m : 13 ∣ m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    ∃ p ∈ m.primeFactors,
      (p % 13 = 1 ∧ m.factorization p % 13 = 6) ∨
        ((p % 13 = 3 ∨ p % 13 = 9) ∧ m.factorization p % 3 = 1) := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact absurd hm (by decide)
  have h13sig : 13 ∣ sigma 1 (m ^ 2) := by
    rw [heq, totient_sq, pow_two]
    exact dvd_add (dvd_mul_of_dvd_left h13m m) (dvd_mul_of_dvd_left h13m (Nat.totient m))
  exact (thirteen_dvd_sigma_sq_iff m hm0).mp h13sig

end A228947

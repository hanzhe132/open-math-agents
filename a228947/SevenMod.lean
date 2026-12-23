import Mathlib

open ArithmeticFunction

namespace A228947

/-- Sum over a full block of three vanishes mod 7 when p ≡ 2 or 4 (mod 7). -/
lemma pow_three_mod_seven {p : ℕ} (hp : p % 7 = 2 ∨ p % 7 = 4) : p ^ 3 % 7 = 1 := by
  rcases hp with h | h
  · rw [Nat.pow_mod, h]
  · rw [Nat.pow_mod, h]

lemma block_three_mod_seven {p : ℕ} (hp : p % 7 = 2 ∨ p % 7 = 4) :
    (∑ i ∈ Finset.range 3, p ^ i) % 7 = 0 := by
  have hs : (∑ i ∈ Finset.range 3, p ^ i) = 1 + p + p ^ 2 := by
    simp [Finset.sum_range_succ, add_assoc]
  rw [hs]
  rcases hp with h | h
  · have h2 : p ^ 2 % 7 = 4 := by rw [Nat.pow_mod, h]
    omega
  · have h2 : p ^ 2 % 7 = 2 := by rw [Nat.pow_mod, h]
    omega

lemma sum_three_mul_mod_seven {p : ℕ} (hp : p % 7 = 2 ∨ p % 7 = 4) (k : ℕ) :
    (∑ i ∈ Finset.range (3 * k), p ^ i) % 7 = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 3 * (k + 1) = 3 * k + 3 by ring, Finset.sum_range_add]
    have hblock : (∑ i ∈ Finset.range 3, p ^ (3 * k + i)) =
        p ^ (3 * k) * (∑ i ∈ Finset.range 3, p ^ i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_add]
    rw [Nat.add_mod, ih, Nat.zero_add, hblock, Nat.mul_mod,
      block_three_mod_seven hp, Nat.mul_zero, Nat.zero_mod]

lemma sum_three_k_add_one_mod_seven {p : ℕ} (hp : p % 7 = 2 ∨ p % 7 = 4) (k : ℕ) :
    (∑ i ∈ Finset.range (3 * k + 1), p ^ i) % 7 = 1 := by
  have hsplit : (∑ i ∈ Finset.range (3 * k + 1), p ^ i) =
      (∑ i ∈ Finset.range (3 * k), p ^ i) + p ^ (3 * k) := by
    rw [Finset.sum_range_succ]
  have hpow : p ^ (3 * k) % 7 = 1 := by
    rw [pow_mul, Nat.pow_mod, pow_three_mod_seven hp, one_pow,
      Nat.mod_eq_of_lt (by norm_num)]
  rw [hsplit, Nat.add_mod, sum_three_mul_mod_seven hp k, Nat.zero_add, hpow]

lemma sum_three_k_add_two_mod_seven {p : ℕ} (hp : p % 7 = 2 ∨ p % 7 = 4) (k : ℕ) :
    (∑ i ∈ Finset.range (3 * k + 2), p ^ i) % 7 = (1 + p) % 7 := by
  have hsplit : (∑ i ∈ Finset.range (3 * k + 2), p ^ i) =
      (∑ i ∈ Finset.range (3 * k), p ^ i) +
        (∑ i ∈ Finset.range 2, p ^ (3 * k + i)) := by
    rw [show 3 * k + 2 = 3 * k + 2 by ring, Finset.sum_range_add]
  have hblock : (∑ i ∈ Finset.range 2, p ^ (3 * k + i)) =
      p ^ (3 * k) * (∑ i ∈ Finset.range 2, p ^ i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add]
  have htwo : (∑ i ∈ Finset.range 2, p ^ i) = 1 + p := by
    simp [Finset.sum_range_succ, add_assoc]
  have hpow : p ^ (3 * k) % 7 = 1 := by
    rw [pow_mul, Nat.pow_mod, pow_three_mod_seven hp, one_pow,
      Nat.mod_eq_of_lt (by norm_num)]
  rw [hsplit, Nat.add_mod, sum_three_mul_mod_seven hp k, Nat.zero_add, hblock, htwo, Nat.mul_mod, hpow, Nat.one_mul]
  simp only [Nat.mod_mod]

lemma geom_order_three_mod_seven {p e : ℕ} (hp : p % 7 = 2 ∨ p % 7 = 4) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 7 = 0 ↔ e % 3 = 1 := by
  have hs : (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 7 =
      if e % 3 = 0 then 1 else if e % 3 = 1 then 0 else (1 + p) % 7 := by
    have hsplit : e = 3 * (e / 3) + e % 3 := by
      have := Nat.div_add_mod e 3
      omega
    have hr : e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2 := by
      have := Nat.mod_lt e (by norm_num : 0 < 3)
      omega
    rcases hr with h | h | h
    · rw [h] at hsplit ⊢
      have hexp : 2 * e + 1 = 3 * (2 * (e / 3)) + 1 := by omega
      rw [hexp, sum_three_k_add_one_mod_seven hp]
      simp
    · rw [h] at hsplit ⊢
      have hexp : 2 * e + 1 = 3 * (2 * (e / 3) + 1) := by omega
      rw [hexp, sum_three_mul_mod_seven hp]
      simp
    · rw [h] at hsplit ⊢
      have hexp : 2 * e + 1 = 3 * (2 * (e / 3) + 1) + 2 := by omega
      rw [hexp, sum_three_k_add_two_mod_seven hp]
      simp
  rw [hs]
  have hr : e % 3 = 0 ∨ e % 3 = 1 ∨ e % 3 = 2 := by
    have := Nat.mod_lt e (by norm_num : 0 < 3)
    omega
  rcases hr with h | h | h
  · simp [h]
  · simp [h]
  · have h1p : (1 + p) % 7 ≠ 0 := by
      rcases hp with hp2 | hp4
      · omega
      · omega
    simp [h, h1p]

lemma geom_zero_mod_seven {p : ℕ} (hp : p % 7 = 0) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 7 = if n = 0 then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, if_neg (Nat.succ_ne_zero n)]
    by_cases hn : n = 0
    · subst n
      simp
    · have hpow : p ^ n % 7 = 0 := by
        rw [Nat.pow_mod, hp]
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        simp [hnpos.ne']
      rw [if_neg hn, hpow, Nat.add_zero]

lemma geom_one_mod_seven {p : ℕ} (hp : p % 7 = 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 7 = n % 7 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp]
    simp only [one_pow]
    omega

lemma pow_two_mod_seven_neg_one {p : ℕ} (hp : p % 7 = 6) : p ^ 2 % 7 = 1 := by
  rw [pow_two, Nat.mul_mod, hp]

lemma pow_even_mod_seven_neg_one {p : ℕ} (hp : p % 7 = 6) (k : ℕ) :
    p ^ (2 * k) % 7 = 1 := by
  rw [pow_mul, Nat.pow_mod, pow_two_mod_seven_neg_one hp, one_pow,
    Nat.mod_eq_of_lt (by norm_num)]

lemma pow_odd_mod_seven_neg_one {p : ℕ} (hp : p % 7 = 6) (k : ℕ) :
    p ^ (2 * k + 1) % 7 = 6 := by
  rw [show 2 * k + 1 = 1 + 2 * k by ring, pow_add, pow_one, Nat.mul_mod, hp,
    pow_even_mod_seven_neg_one hp]

lemma geom_neg_one_mod_seven {p : ℕ} (hp : p % 7 = 6) (e : ℕ) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 7 = 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hsplit : (∑ i ∈ Finset.range (2 * (e + 1) + 1), p ^ i) =
        (∑ i ∈ Finset.range (2 * e + 1), p ^ i) +
          p ^ (2 * e + 1) + p ^ (2 * e + 2) := by
      rw [show 2 * (e + 1) + 1 = 2 * e + 1 + 1 + 1 by ring,
        Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    rw [hsplit]
    have h1 := ih
    have h2 := pow_odd_mod_seven_neg_one hp e
    have h3' : p ^ (2 * e + 2) % 7 = 1 := by
      simpa [show 2 * (e + 1) = 2 * e + 2 by ring] using pow_even_mod_seven_neg_one hp (e + 1)
    omega

lemma pow_six_mod_seven {p : ℕ} (hp : p % 7 = 3 ∨ p % 7 = 5) : p ^ 6 % 7 = 1 := by
  rcases hp with h | h
  · rw [Nat.pow_mod, h]
  · rw [Nat.pow_mod, h]

lemma pow_odd_mod_seven_ne_one {p : ℕ} (hp : p % 7 = 3 ∨ p % 7 = 5) (e : ℕ) :
    p ^ (2 * e + 1) % 7 ≠ 1 := by
  let q := e / 3
  let r := e % 3
  have hdecomp : e = 3 * q + r := by
    have := Nat.div_add_mod e 3
    dsimp [q, r]
    omega
  have hr : r = 0 ∨ r = 1 ∨ r = 2 := by
    dsimp [r]
    have := Nat.mod_lt e (by norm_num : 0 < 3)
    omega
  have hp6 := pow_six_mod_seven hp
  have hpowmod : p ^ (2 * e + 1) % 7 = p ^ (2 * r + 1) % 7 := by
    have h1 : p ^ (2 * e + 1) = p ^ (6 * q) * p ^ (2 * r + 1) := by
      have hexp : 2 * e + 1 = 6 * q + (2 * r + 1) := by omega
      rw [hexp, pow_add]
    rw [h1, Nat.mul_mod, show p ^ (6 * q) = (p ^ 6) ^ q by rw [pow_mul],
      Nat.pow_mod, hp6]
    simp [Nat.mod_mod]
  rw [hpowmod]
  rcases hr with h | h | h
  · rw [h]
    rcases hp with hp3 | hp5
    · simp [hp3]
    · simp [hp5]
  · rw [h]
    rcases hp with hp3 | hp5
    · rw [Nat.pow_mod, hp3]; norm_num
    · rw [Nat.pow_mod, hp5]; norm_num
  · rw [h]
    rcases hp with hp3 | hp5
    · rw [Nat.pow_mod, hp3]; norm_num
    · rw [Nat.pow_mod, hp5]; norm_num

lemma seven_dvd_sigma_prime_pow {p e : ℕ} (hp : p.Prime) :
    7 ∣ sigma 1 (p ^ (2 * e)) ↔
      (p % 7 = 1 ∧ e % 7 = 3) ∨ ((p % 7 = 2 ∨ p % 7 = 4) ∧ e % 3 = 1) := by
  rw [sigma_one_apply_prime_pow hp, Nat.dvd_iff_mod_eq_zero]
  have hpmod : p % 7 = 0 ∨ p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 3 ∨
      p % 7 = 4 ∨ p % 7 = 5 ∨ p % 7 = 6 := by
    have := Nat.mod_lt p (by norm_num : 0 < 7)
    omega
  rcases hpmod with h | h | h | h | h | h | h
  · have hz := geom_zero_mod_seven h (2 * e + 1)
    have hne : 2 * e + 1 ≠ 0 := by omega
    rw [hz, if_neg hne]
    simp [h]
  · rw [geom_one_mod_seven h (2 * e + 1)]
    have hiff : (2 * e + 1) % 7 = 0 ↔ e % 7 = 3 := by omega
    rw [hiff]
    simp [h]
  · rw [geom_order_three_mod_seven (p := p) (e := e) (Or.inl h)]
    simp [h]
  · have hne : (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 7 ≠ 0 := by
      intro h0
      have hgeom : (p - 1) * (∑ i ∈ Finset.range (2 * e + 1), p ^ i) + 1 =
          p ^ (2 * e + 1) := by
        have h1 : 1 ≤ p := hp.one_lt.le
        induction (2 * e + 1) with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, mul_add, pow_succ']
          have h2 : (p - 1) * p ^ n + p ^ n = p * p ^ n := by
            calc (p - 1) * p ^ n + p ^ n = (p - 1 + 1) * p ^ n := by ring
              _ = p * p ^ n := by rw [Nat.sub_add_cancel h1]
          omega
      have hp1 : p ^ (2 * e + 1) % 7 = 1 := by
        rw [← hgeom, Nat.add_mod, Nat.mul_mod, h0, Nat.mul_zero]
      exact pow_odd_mod_seven_ne_one (Or.inl h) e hp1
    simp [hne, h]
  · rw [geom_order_three_mod_seven (p := p) (e := e) (Or.inr h)]
    simp [h]
  · have hne : (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 7 ≠ 0 := by
      intro h0
      have hgeom : (p - 1) * (∑ i ∈ Finset.range (2 * e + 1), p ^ i) + 1 =
          p ^ (2 * e + 1) := by
        have h1 : 1 ≤ p := hp.one_lt.le
        induction (2 * e + 1) with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, mul_add, pow_succ']
          have h2 : (p - 1) * p ^ n + p ^ n = p * p ^ n := by
            calc (p - 1) * p ^ n + p ^ n = (p - 1 + 1) * p ^ n := by ring
              _ = p * p ^ n := by rw [Nat.sub_add_cancel h1]
          omega
      have hp1 : p ^ (2 * e + 1) % 7 = 1 := by
        rw [← hgeom, Nat.add_mod, Nat.mul_mod, h0, Nat.mul_zero]
      exact pow_odd_mod_seven_ne_one (Or.inr h) e hp1
    simp [hne, h]
  · rw [geom_neg_one_mod_seven h e]
    simp [h]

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

lemma seven_dvd_sigma_sq_iff (m : ℕ) (hm0 : m ≠ 0) :
    (7 ∣ sigma 1 (m ^ 2)) ↔
      ∃ p ∈ m.primeFactors,
        (p % 7 = 1 ∧ m.factorization p % 7 = 3) ∨
          ((p % 7 = 2 ∨ p % 7 = 4) ∧ m.factorization p % 3 = 1) := by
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
  have hsevenprime : Nat.Prime 7 := by norm_num
  constructor
  · intro hdvd
    have := (Nat.prime_iff.mp hsevenprime).dvd_finsetProd_iff
      (S := m.primeFactors)
      (g := fun p => sigma 1 (p ^ (2 * m.factorization p)))
    rw [this] at hdvd
    obtain ⟨p, hp, hdiv⟩ := hdvd
    exact ⟨p, hp, (seven_dvd_sigma_prime_pow (Nat.prime_of_mem_primeFactors hp)).mp hdiv⟩
  · rintro ⟨p, hp, hcond⟩
    have hdivp : 7 ∣ sigma 1 (p ^ (2 * m.factorization p)) :=
      (seven_dvd_sigma_prime_pow (p := p) (e := m.factorization p)
        (Nat.prime_of_mem_primeFactors hp)).mpr hcond
    exact dvd_trans hdivp
      (Finset.dvd_prod_of_mem (fun q => sigma 1 (q ^ (2 * m.factorization q))) hp)

lemma seven_dvd_imp_of_solution {m : ℕ} (hm : Odd m) (h7m : 7 ∣ m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    ∃ p ∈ m.primeFactors,
      (p % 7 = 1 ∧ m.factorization p % 7 = 3) ∨
        ((p % 7 = 2 ∨ p % 7 = 4) ∧ m.factorization p % 3 = 1) := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact absurd hm (by decide)
  have h7sig : 7 ∣ sigma 1 (m ^ 2) := by
    rw [heq, totient_sq, pow_two]
    exact dvd_add (dvd_mul_of_dvd_left h7m m) (dvd_mul_of_dvd_left h7m (Nat.totient m))
  exact (seven_dvd_sigma_sq_iff m hm0).mp h7sig

end A228947




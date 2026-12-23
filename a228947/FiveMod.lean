import Mathlib

open ArithmeticFunction

namespace A228947

lemma pow_four_mod_five {p : ℕ} (hp : p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4) :
    p ^ 4 % 5 = 1 := by
  rcases hp with h | h | h <;>
    rw [Nat.pow_mod, h] <;> norm_num

lemma block_four_mod_five {p : ℕ} (hp : p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4) :
    (∑ i ∈ Finset.range 4, p ^ i) % 5 = 0 := by
  have hs : (∑ i ∈ Finset.range 4, p ^ i) = 1 + p + p ^ 2 + p ^ 3 := by
    simp [Finset.sum_range_succ, add_assoc]
  rw [hs]
  rcases hp with h | h | h
  · have h2 : p ^ 2 % 5 = 4 := by rw [Nat.pow_mod, h]
    have h3 : p ^ 3 % 5 = 3 := by rw [Nat.pow_mod, h]
    omega
  · have h2 : p ^ 2 % 5 = 4 := by rw [Nat.pow_mod, h]
    have h3 : p ^ 3 % 5 = 2 := by rw [Nat.pow_mod, h]
    omega
  · have h2 : p ^ 2 % 5 = 1 := by rw [Nat.pow_mod, h]
    have h3 : p ^ 3 % 5 = 4 := by rw [Nat.pow_mod, h]
    omega

lemma pow_four_mul_mod_five {p : ℕ} (hp : p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4)
    (k : ℕ) : p ^ (4 * k) % 5 = 1 := by
  rw [pow_mul, Nat.pow_mod, pow_four_mod_five hp, one_pow, Nat.mod_eq_of_lt (by norm_num)]

lemma sum_four_mul_mod_five {p : ℕ} (hp : p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4)
    (k : ℕ) : (∑ i ∈ Finset.range (4 * k), p ^ i) % 5 = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 * k + 4 by ring, Finset.sum_range_add]
    have hblock : (∑ i ∈ Finset.range 4, p ^ (4 * k + i)) =
        p ^ (4 * k) * (∑ i ∈ Finset.range 4, p ^ i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_add]
    rw [Nat.add_mod, ih, Nat.zero_add, hblock, Nat.mul_mod, block_four_mod_five hp,
      Nat.mul_zero, Nat.zero_mod]

lemma sum_four_k_add_one {p : ℕ} (hp : p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4)
    (k : ℕ) : (∑ i ∈ Finset.range (4 * k + 1), p ^ i) % 5 = 1 := by
  have hsplit : (∑ i ∈ Finset.range (4 * k + 1), p ^ i) =
      (∑ i ∈ Finset.range (4 * k), p ^ i) + p ^ (4 * k) := by
    rw [Finset.sum_range_succ]
  rw [hsplit, Nat.add_mod, sum_four_mul_mod_five hp k, Nat.zero_add,
    pow_four_mul_mod_five hp k, Nat.mod_eq_of_lt (by norm_num)]

lemma sum_four_k_add_three {p : ℕ} (hp : p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4)
    (k : ℕ) :
    (∑ i ∈ Finset.range (4 * k + 3), p ^ i) % 5 = (1 + p + p ^ 2) % 5 := by
  have hsplit : (∑ i ∈ Finset.range (4 * k + 3), p ^ i) =
      (∑ i ∈ Finset.range (4 * k), p ^ i) +
        (∑ i ∈ Finset.range 3, p ^ (4 * k + i)) := by
    rw [show 4 * k + 3 = 4 * k + 3 by ring, Finset.sum_range_add]
  have hblock : (∑ i ∈ Finset.range 3, p ^ (4 * k + i)) =
      p ^ (4 * k) * (∑ i ∈ Finset.range 3, p ^ i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_add]
  have hthree : (∑ i ∈ Finset.range 3, p ^ i) = 1 + p + p ^ 2 := by
    simp [Finset.sum_range_succ, add_assoc]
  rw [hsplit, Nat.add_mod, sum_four_mul_mod_five hp k, Nat.zero_add, hblock, hthree,
    Nat.mul_mod, pow_four_mul_mod_five hp k, Nat.one_mul]
  simp only [Nat.mod_mod]

lemma geom_zero_mod_five {p : ℕ} (hp : p % 5 = 0) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 5 = if n = 0 then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, if_neg (Nat.succ_ne_zero n)]
    by_cases hn : n = 0
    · subst n
      simp
    · have hpow : p ^ n % 5 = 0 := by
        rw [Nat.pow_mod, hp]
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        simp [hnpos.ne']
      rw [if_neg hn, hpow, Nat.add_zero]

lemma geom_one_mod_five {p : ℕ} (hp : p % 5 = 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, p ^ i) % 5 = n % 5 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hp]
    simp only [one_pow]
    omega

lemma geom_sum_five_residue {p e : ℕ} (hp : p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4) :
    (∑ i ∈ Finset.range (2 * e + 1), p ^ i) % 5 ≠ 0 := by
  rcases Nat.even_or_odd e with ⟨k, hk⟩ | ⟨k, hk⟩
  · have he : e = 2 * k := by omega
    rw [he, show 2 * (2 * k) + 1 = 4 * k + 1 by ring, sum_four_k_add_one hp k]
    norm_num
  · have he : e = 2 * k + 1 := by omega
    rw [he, show 2 * (2 * k + 1) + 1 = 4 * k + 3 by ring, sum_four_k_add_three hp k]
    rcases hp with h | h | h
    · have h2 : p ^ 2 % 5 = 4 := by rw [Nat.pow_mod, h]
      omega
    · have h2 : p ^ 2 % 5 = 4 := by rw [Nat.pow_mod, h]
      omega
    · have h2 : p ^ 2 % 5 = 1 := by rw [Nat.pow_mod, h]
      omega

lemma five_dvd_sigma_prime_pow {p e : ℕ} (hp : p.Prime) :
    5 ∣ sigma 1 (p ^ (2 * e)) ↔ p % 5 = 1 ∧ e % 5 = 2 := by
  rw [sigma_one_apply_prime_pow hp, Nat.dvd_iff_mod_eq_zero]
  have hpmod : p % 5 = 0 ∨ p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by
    have := Nat.mod_lt p (by norm_num : 0 < 5)
    omega
  rcases hpmod with h | h | h | h | h
  · have hz := geom_zero_mod_five h (2 * e + 1)
    have hne : 2 * e + 1 ≠ 0 := by omega
    rw [hz, if_neg hne]
    simp [h]
  · rw [geom_one_mod_five h (2 * e + 1)]
    have : (2 * e + 1) % 5 = 0 ↔ e % 5 = 2 := by omega
    rw [this]
    simp [h]
  · have hne := geom_sum_five_residue (p := p) (e := e) (Or.inl h)
    simpa [hne, h]
  · have hne := geom_sum_five_residue (p := p) (e := e) (Or.inr (Or.inl h))
    simpa [hne, h]
  · have hne := geom_sum_five_residue (p := p) (e := e) (Or.inr (Or.inr h))
    simpa [hne, h]

lemma five_dvd_sigma_sq_iff (m : ℕ) (hm0 : m ≠ 0) :
    (5 ∣ sigma 1 (m ^ 2)) ↔
      ∃ p ∈ m.primeFactors, p % 5 = 1 ∧ m.factorization p % 5 = 2 := by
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
  rw [show (5 : ℕ) = 5 by rfl]
  have hfiveprime : Nat.Prime 5 := by norm_num
  constructor
  · intro hdvd
    have := (Nat.prime_iff.mp hfiveprime).dvd_finsetProd_iff
      (S := m.primeFactors)
      (g := fun p => sigma 1 (p ^ (2 * m.factorization p)))
    rw [this] at hdvd
    obtain ⟨p, hp, hdiv⟩ := hdvd
    exact ⟨p, hp, (five_dvd_sigma_prime_pow (Nat.prime_of_mem_primeFactors hp)).mp hdiv⟩
  · rintro ⟨p, hp, hcond⟩
    have hdivp : 5 ∣ sigma 1 (p ^ (2 * m.factorization p)) :=
      (five_dvd_sigma_prime_pow (p := p) (e := m.factorization p)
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

/-- Key new reduction fact: if `5 | m` and `m` solves the equation, then some
prime factor `p ≡ 1 (mod 5)` has exponent `≡ 2 (mod 5)`. -/
lemma five_dvd_imp_of_solution {m : ℕ} (hm : Odd m) (h5m : 5 ∣ m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    ∃ p ∈ m.primeFactors, p % 5 = 1 ∧ m.factorization p % 5 = 2 := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact absurd hm (by decide)
  have h5sig : 5 ∣ sigma 1 (m ^ 2) := by
    rw [heq, totient_sq, pow_two]
    exact dvd_add (dvd_mul_of_dvd_left h5m m) (dvd_mul_of_dvd_left h5m (Nat.totient m))
  exact (five_dvd_sigma_sq_iff m hm0).mp h5sig

end A228947
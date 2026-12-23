import Mathlib

open ArithmeticFunction

namespace A228947

/-- If every value of `f` on `s` is even, then `2 ^ s.card` divides their product. -/
lemma pow_card_dvd_prod {s : Finset ℕ} {f : ℕ → ℕ}
    (h : ∀ p ∈ s, 2 ∣ f p) : 2 ^ s.card ∣ ∏ p ∈ s, f p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h2a : 2 ∣ f a := h a (Finset.mem_insert_self a s)
    have h2s : 2 ^ s.card ∣ ∏ p ∈ s, f p :=
      ih (fun p hp => h p (Finset.mem_insert_of_mem hp))
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ]
    calc 2 ^ s.card * 2
        ∣ (∏ p ∈ s, f p) * f a := Nat.mul_dvd_mul h2s h2a
      _ = f a * ∏ p ∈ s, f p := by ring

/-- For odd `m`, each prime factor is odd, so `2 ^ ω(m) ∣ φ(m)`. -/
lemma two_pow_primeFactors_card_dvd_totient {m : ℕ} (hm : Odd m) :
    2 ^ m.primeFactors.card ∣ Nat.totient m := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact absurd hm (by decide)
  have hprod : 2 ^ m.primeFactors.card ∣ ∏ p ∈ m.primeFactors, (p - 1) := by
    apply pow_card_dvd_prod
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hpodd : Odd p := Odd.of_dvd_nat hm hpd
    obtain ⟨k, hk⟩ := hpodd
    exact ⟨k, by omega⟩
  rw [Nat.totient_eq_div_primeFactors_mul]
  exact dvd_mul_of_dvd_right hprod _

/-- For odd `m` with at least four distinct prime factors, `16 ∣ φ(m)`. -/
lemma sixteen_dvd_totient {m : ℕ} (hm : Odd m) (h4 : 4 ≤ m.primeFactors.card) :
    16 ∣ Nat.totient m := by
  have h2 := two_pow_primeFactors_card_dvd_totient hm
  have hpow : 2 ^ 4 ∣ 2 ^ m.primeFactors.card :=
    Nat.pow_dvd_pow 2 h4
  norm_num at hpow
  exact dvd_trans hpow h2

/-- `φ(m^2) = m * φ(m)`. -/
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

/-- New universal necessary condition: any odd solution with ω(m) ≥ 4 satisfies
`σ(m^2) ≡ m^2 (mod 16)`. -/
theorem sigma_sq_mod_sixteen {m : ℕ} (hm : Odd m) (h4 : 4 ≤ m.primeFactors.card)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    sigma 1 (m ^ 2) % 16 = m ^ 2 % 16 := by
  have h16m : 16 ∣ Nat.totient m := sixteen_dvd_totient hm h4
  have h16 : 16 ∣ Nat.totient (m ^ 2) := by
    rw [totient_sq]
    exact dvd_mul_of_dvd_right h16m m
  have h0 : Nat.totient (m ^ 2) % 16 = 0 := Nat.mod_eq_zero_of_dvd h16
  rw [heq, Nat.add_mod, h0, Nat.add_zero, Nat.mod_mod]

/-- Universal divisibility: any solution satisfies `m ∣ σ(m^2)`. -/
theorem m_dvd_sigma_sq_of_solution {m : ℕ}
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    m ∣ sigma 1 (m ^ 2) := by
  rw [heq, totient_sq, pow_two]
  exact ⟨m + Nat.totient m, by ring⟩

/-- Exact 2-adic valuation condition: for an odd solution,
`v₂(σ(m^2) - m^2) = v₂(φ(m))` (equivalently `v₂(φ(m))` is exact). -/ 
theorem two_adic_val_sigma_sub_eq_totient {m : ℕ} (hm : Odd m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    padicValNat 2 (sigma 1 (m ^ 2) - m ^ 2) = padicValNat 2 (Nat.totient m) := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact absurd hm (by decide)
  have hsub : sigma 1 (m ^ 2) - m ^ 2 = m * Nat.totient m := by
    rw [heq, totient_sq]
    omega
  rw [hsub]
  have hphi0 : Nat.totient m ≠ 0 :=
    (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm0)).ne'
  have hmval : padicValNat 2 m = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro h2
    exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h2)
  rw [padicValNat.mul hm0 hphi0, hmval, zero_add]

/-- Generalized version: for any odd solution `m`, `σ(m^2) ≡ m^2 (mod 2^ω(m))`. -/
theorem sigma_sq_mod_two_pow_card {m : ℕ} (hm : Odd m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    sigma 1 (m ^ 2) % 2 ^ m.primeFactors.card =
      m ^ 2 % 2 ^ m.primeFactors.card := by
  have hdiv : 2 ^ m.primeFactors.card ∣ Nat.totient m :=
    two_pow_primeFactors_card_dvd_totient hm
  have hdiv2 : 2 ^ m.primeFactors.card ∣ Nat.totient (m ^ 2) := by
    rw [totient_sq]
    exact dvd_mul_of_dvd_right hdiv m
  have h0 : Nat.totient (m ^ 2) % 2 ^ m.primeFactors.card = 0 :=
    Nat.mod_eq_zero_of_dvd hdiv2
  rw [heq, Nat.add_mod, h0, Nat.add_zero, Nat.mod_mod]

/-- Explicit frontier form: for any odd solution with at least five prime factors,
`32 ∣ φ(m)`, hence `σ(m^2) ≡ m^2 (mod 32)`. -/
theorem sigma_sq_mod_thirty_two {m : ℕ} (hm : Odd m) (h5 : 5 ≤ m.primeFactors.card)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    sigma 1 (m ^ 2) % 32 = m ^ 2 % 32 := by
  have h := sigma_sq_mod_two_pow_card hm heq
  have hpow : 2 ^ 5 ∣ 2 ^ m.primeFactors.card := Nat.pow_dvd_pow 2 h5
  norm_num at hpow
  have hmod : sigma 1 (m ^ 2) ≡ m ^ 2 [MOD 2 ^ m.primeFactors.card] := h
  have h' : sigma 1 (m ^ 2) ≡ m ^ 2 [MOD 32] :=
    Nat.ModEq.of_dvd hpow hmod
  simpa [Nat.ModEq] using h'

/-- Explicit frontier form: for any odd solution with at least six prime factors,
`64 ∣ φ(m)`, hence `σ(m^2) ≡ m^2 (mod 64)`. -/
theorem sigma_sq_mod_sixty_four {m : ℕ} (hm : Odd m) (h6 : 6 ≤ m.primeFactors.card)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    sigma 1 (m ^ 2) % 64 = m ^ 2 % 64 := by
  have h := sigma_sq_mod_two_pow_card hm heq
  have hpow : 2 ^ 6 ∣ 2 ^ m.primeFactors.card := Nat.pow_dvd_pow 2 h6
  norm_num at hpow
  have hmod : sigma 1 (m ^ 2) ≡ m ^ 2 [MOD 2 ^ m.primeFactors.card] := h
  have h' : sigma 1 (m ^ 2) ≡ m ^ 2 [MOD 64] :=
    Nat.ModEq.of_dvd hpow hmod
  simpa [Nat.ModEq] using h'

end A228947
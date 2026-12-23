import RatioIdentity
import StrongDemand
import ExactBalance
import UniqueMod3
import SourceCapacity
import ResidueDivisibility
import UniqueMod3Largest
import UniqueMod3Orders

open ArithmeticFunction

namespace A228947

/-- Combined H5b-style consequence: a nonzero odd solution with at least four prime
factors and `3` in the support cannot be squarefree. Therefore at least one support
prime has exponent at least `2`. -/
theorem h5b_nonsquarefree_of_solution {m : ℕ} (hm0 : m ≠ 0) (hodd : Odd m)
    (hω : 4 ≤ m.primeFactors.card)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (h3 : 3 ∈ m.primeFactors) :
    ∃ q ∈ m.primeFactors, 2 ≤ m.factorization q := by
  classical
  by_contra hnex
  have hsqfree : ∀ q ∈ m.primeFactors, m.factorization q = 1 := by
    intro q hq
    have hqPrime := Nat.prime_of_mem_primeFactors hq
    have hpos : 1 ≤ m.factorization q :=
      hqPrime.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hq)
    have hnot : ¬ 2 ≤ m.factorization q := by
      intro h2
      exact hnex ⟨q, hq, h2⟩
    omega
  exact squarefree_H5b_excluded hm0 hodd hω heq hsqfree h3

/-- Modulo-3 dichotomy for H5b-type solutions: with at least one support prime
`1 mod 3`, either there is a unique such prime `q` and its exponent obeys the
exponential lower bound `3^(2 v_3(m)) ≤ 2 v_q(m) + 1`, or there are at least two
such primes and their 3-adic weights satisfy the exact balance. -/
theorem h5b_mod3_dichotomy {m : ℕ} (hm0 : m ≠ 0)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (h3 : 3 ∈ m.primeFactors)
    (hnonempty : ∃ p ∈ m.primeFactors, p % 3 = 1) :
    (∃ q, mod3OnePrimes m = {q} ∧
      3 ^ (2 * m.factorization 3) ≤ 2 * m.factorization q + 1) ∨
    (2 ≤ (mod3OnePrimes m).card ∧
      ∑ q ∈ mod3OnePrimes m, padicValNat 3 (2 * m.factorization q + 1) =
        2 * m.factorization 3) := by
  classical
  obtain ⟨p, hpS, hpmod⟩ := hnonempty
  have hpos : 0 < (mod3OnePrimes m).card := by
    exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, hpmod⟩⟩
  by_cases hsmall : (mod3OnePrimes m).card < 2
  · have hcard1 : (mod3OnePrimes m).card = 1 := by omega
    obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard1
    exact Or.inl ⟨q, hq, unique_mod3_source_pow_le hm0 heq h3 hq⟩
  · have hcard : 2 ≤ (mod3OnePrimes m).card := by omega
    exact Or.inr ⟨hcard, mod3_balance_of_solution hm0 heq h3 hcard⟩

end A228947
import ValuationGraph

open ArithmeticFunction

namespace A228947

/-- A single target prime power divides its source sigma-factor. -/
theorem target_edge_power_dvd_source_sigma {m s t : ℕ}
    (hs : s ∈ m.primeFactors) (ht : t ∈ m.primeFactors) :
    t ^ edgeVal m s t ∣ sigma 1 (s ^ (2 * m.factorization s)) := by
  classical
  haveI : Fact t.Prime := ⟨Nat.prime_of_mem_primeFactors ht⟩
  unfold edgeVal
  have hS0 : sigma 1 (s ^ (2 * m.factorization s)) ≠ 0 :=
    (ArithmeticFunction.sigma_pos 1 _
      (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hs).ne_zero)).ne'
  exact (padicValNat_dvd_iff_le (p := t)
    (a := sigma 1 (s ^ (2 * m.factorization s)))
    (n := padicValNat t (sigma 1 (s ^ (2 * m.factorization s)))) hS0).mpr le_rfl

/-- Per-source capacity: for a fixed support prime `s`, the product of all target
prime powers supplied by `σ(s^(2 v_s(m)))` on support vertices different from `s`
divides that source sigma-factor. -/
theorem source_supply_dvd_sigma {m s : ℕ} (hm0 : m ≠ 0)
    (hs : s ∈ m.primeFactors) :
    (∏ t ∈ m.primeFactors.erase s, t ^ edgeVal m s t) ∣
      sigma 1 (s ^ (2 * m.factorization s)) := by
  classical
  let N : ℕ := sigma 1 (s ^ (2 * m.factorization s))
  have hmain : ∀ T ⊆ m.primeFactors.erase s,
      (∏ t ∈ T, t ^ edgeVal m s t) ∣ N := by
    intro T
    refine Finset.induction_on T ?_ ?_
    · intro _
      simp
    · intro a T ha ih hsub
      have haS : a ∈ m.primeFactors.erase s := hsub (Finset.mem_insert_self a T)
      have haPrime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase haS)
      have hTsub : T ⊆ m.primeFactors.erase s :=
        fun x hx => hsub (Finset.mem_insert_of_mem hx)
      have hdiva : a ^ edgeVal m s a ∣ N := by
        dsimp [N]
        exact target_edge_power_dvd_source_sigma hs (Finset.mem_of_mem_erase haS)
      have hdivT : (∏ t ∈ T, t ^ edgeVal m s t) ∣ N := ih hTsub
      have hcop : Nat.Coprime (a ^ edgeVal m s a)
          (∏ t ∈ T, t ^ edgeVal m s t) := by
        have hbase : Nat.Coprime a (∏ t ∈ T, t ^ edgeVal m s t) := by
          refine Nat.Coprime.prod_right ?_
          intro t ht
          have htPrime := Nat.prime_of_mem_primeFactors
            (Finset.mem_of_mem_erase (hTsub ht))
          have hat : a ≠ t := by
            intro h
            subst h
            exact ha ht
          have hnot : ¬ t ∣ a := by
            intro htd
            have hta : t = a := (Nat.prime_dvd_prime_iff_eq htPrime haPrime).mp htd
            exact hat hta.symm
          exact htPrime.coprime_pow_of_not_dvd hnot
        exact hbase.pow_left _
      have hmul := hcop.mul_dvd_of_dvd_of_dvd hdiva hdivT
      simpa [Finset.prod_insert ha] using hmul
  exact hmain (m.primeFactors.erase s) (by intro x hx; exact hx)

/-- Numerical form of the source capacity bound. -/
theorem source_supply_le_sigma {m s : ℕ} (hm0 : m ≠ 0)
    (hs : s ∈ m.primeFactors) :
    (∏ t ∈ m.primeFactors.erase s, t ^ edgeVal m s t) ≤
      sigma 1 (s ^ (2 * m.factorization s)) := by
  have hpos : 0 < sigma 1 (s ^ (2 * m.factorization s)) :=
    ArithmeticFunction.sigma_pos 1 _
      (pow_ne_zero _ (Nat.prime_of_mem_primeFactors hs).ne_zero)
  exact Nat.le_of_dvd hpos (source_supply_dvd_sigma hm0 hs)

end A228947
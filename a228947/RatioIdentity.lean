import ValuationGraph

open ArithmeticFunction

namespace A228947

/-- Finite normalized sum product
\[
L(m)=\prod_{p\mid m}\sum_{j=0}^{2v_p(m)}p^{-j}.
\]
-/
noncomputable def ratioL (m : ℕ) : ℚ :=
  ∏ p ∈ m.primeFactors,
    ∑ j ∈ Finset.range (2 * m.factorization p + 1), ((p : ℚ)⁻¹) ^ j

/-- The support product \(x=\prod_{p\mid m}(1-1/p)\). -/
noncomputable def ratioX (m : ℕ) : ℚ :=
  ∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹)

/-- The complementary product
\(T(m)=\prod_{p\mid m}(1-p^{-(2v_p(m)+1)})\).
-/
noncomputable def ratioT (m : ℕ) : ℚ :=
  ∏ p ∈ m.primeFactors,
    (1 - ((p : ℚ)⁻¹) ^ (2 * m.factorization p + 1))

lemma one_sub_inv_prime_ne_zero {p : ℕ} (hp : p.Prime) :
    (1 : ℚ) - (p : ℚ)⁻¹ ≠ 0 := by
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p : ℚ) ≠ 1 := by
    exact_mod_cast (show p ≠ 1 from hp.ne_one)
  have hfrac : (1 : ℚ) - (p : ℚ)⁻¹ = ((p : ℚ) - 1) / (p : ℚ) := by
    field_simp [hpq]
  rw [hfrac]
  exact div_ne_zero (sub_ne_zero.mpr hp1) hpq

lemma geom_sum_eq_complement {p n : ℕ} (hp : p.Prime) :
    (∑ j ∈ Finset.range n, ((p : ℚ)⁻¹) ^ j)
      = (1 - ((p : ℚ)⁻¹) ^ n) / (1 - (p : ℚ)⁻¹) := by
  rw [eq_div_iff (one_sub_inv_prime_ne_zero hp)]
  exact geom_sum_mul_neg ((p : ℚ)⁻¹) n

lemma ratioL_eq_T_div_X (m : ℕ) :
    ratioL m = ratioT m / ratioX m := by
  classical
  unfold ratioL ratioT ratioX
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have hpprime := Nat.prime_of_mem_primeFactors hp
  exact geom_sum_eq_complement (p := p) (n := 2 * m.factorization p + 1) hpprime

lemma sq_eq_prod_prime_factorization {m : ℕ} (hm0 : m ≠ 0) :
    m ^ 2 = ∏ p ∈ m.primeFactors, p ^ (2 * m.factorization p) := by
  classical
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  rw [← Nat.prod_factorization_pow_eq_self hm2,
    Nat.prod_factorization_eq_prod_primeFactors,
    Nat.primeFactors_pow m (by norm_num : (2 : ℕ) ≠ 0)]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  rw [Nat.factorization_pow]
  simp

lemma sigma_sq_eq_prod_prime_factorization {m : ℕ} (hm0 : m ≠ 0) :
    sigma 1 (m ^ 2) = ∏ p ∈ m.primeFactors, sigma 1 (p ^ (2 * m.factorization p)) := by
  classical
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  rw [isMultiplicative_sigma.multiplicative_factorization _ hm2,
    Nat.prod_factorization_eq_prod_primeFactors,
    Nat.primeFactors_pow m (by norm_num : (2 : ℕ) ≠ 0)]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  rw [Nat.factorization_pow]
  simp

lemma sigma_ratio_eq_ratioL {m : ℕ} (hm0 : m ≠ 0) :
    (sigma 1 (m ^ 2) : ℚ) / ((m ^ 2 : ℕ) : ℚ) = ratioL m := by
  classical
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hm2cast : ((m ^ 2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hm2
  have hfac : m ^ 2 = ∏ p ∈ m.primeFactors, p ^ (2 * m.factorization p) :=
    sq_eq_prod_prime_factorization hm0
  have hfacQ : ((m ^ 2 : ℕ) : ℚ) =
      ∏ p ∈ m.primeFactors, (p : ℚ) ^ (2 * m.factorization p) := by
    exact_mod_cast hfac
  have hsig := sigma_sq_eq_prod_prime_factorization (m := m) hm0
  rw [hsig, hfacQ]
  push_cast
  unfold ratioL
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [sigma_one_apply_prime_pow hp]
  have hcastSum :
      ((∑ j ∈ Finset.range (2 * m.factorization p + 1), p ^ j : ℕ) : ℚ) =
        ∑ j ∈ Finset.range (2 * m.factorization p + 1), (p : ℚ) ^ j := by
    norm_cast
  rw [hcastSum, Finset.sum_div]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hjle : j ≤ 2 * m.factorization p := by
    have hjlt := Finset.mem_range.mp hj
    omega
  have hpow : (p : ℚ) ^ (2 * m.factorization p - j) * (p : ℚ) ^ j =
      (p : ℚ) ^ (2 * m.factorization p) := by
    rw [← pow_add]
    congr 1
    omega
  rw [div_eq_iff (pow_ne_zero _ hpQ), inv_pow]
  calc
    (p : ℚ) ^ (2 * m.factorization p - j)
        = (p : ℚ) ^ (2 * m.factorization p - j) * 1 := by ring
    _ = (p : ℚ) ^ (2 * m.factorization p - j) *
          (((p : ℚ) ^ j) * ((p : ℚ) ^ j)⁻¹) := by
          rw [mul_inv_cancel₀ (pow_ne_zero _ hpQ), mul_one]
    _ = ((p : ℚ) ^ (2 * m.factorization p - j) * (p : ℚ) ^ j) *
          ((p : ℚ) ^ j)⁻¹ := by ring
    _ = (p : ℚ) ^ (2 * m.factorization p) * ((p : ℚ) ^ j)⁻¹ := by rw [hpow]
    _ = ((p : ℚ) ^ j)⁻¹ * (p : ℚ) ^ (2 * m.factorization p) := by ring

lemma phi_ratio_eq_ratioX {m : ℕ} (hm0 : m ≠ 0) :
    (Nat.totient (m ^ 2) : ℚ) / ((m ^ 2 : ℕ) : ℚ) = ratioX m := by
  classical
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hnQ : ((m ^ 2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hm2
  have hnat := Nat.totient_mul_prod_primeFactors (m ^ 2)
  rw [Nat.primeFactors_pow m (by norm_num : (2 : ℕ) ≠ 0)] at hnat
  have hcast :
      (Nat.totient (m ^ 2) : ℚ) * (∏ p ∈ m.primeFactors, (p : ℚ)) =
        ((m ^ 2 : ℕ) : ℚ) * (∏ p ∈ m.primeFactors, ((p - 1 : ℕ) : ℚ)) := by
    have h1 : ((Nat.totient (m ^ 2) * (∏ p ∈ m.primeFactors, p) : ℕ) : ℚ) =
        ((m ^ 2 * (∏ p ∈ m.primeFactors, (p - 1)) : ℕ) : ℚ) := by
      exact_mod_cast hnat
    push_cast at h1
    exact h1
  have hprod_sub :
      (∏ p ∈ m.primeFactors, ((p - 1 : ℕ) : ℚ)) =
        ∏ p ∈ m.primeFactors, ((p : ℚ) - 1) := by
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hpone : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
    exact Nat.cast_sub hpone
  have hPQ : (∏ p ∈ m.primeFactors, (p : ℚ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hratio :
      (Nat.totient (m ^ 2) : ℚ) / ((m ^ 2 : ℕ) : ℚ) =
        (∏ p ∈ m.primeFactors, ((p : ℚ) - 1)) /
          (∏ p ∈ m.primeFactors, (p : ℚ)) := by
    rw [div_eq_div_iff hnQ hPQ, hcast, hprod_sub]
    ring
  rw [hratio]
  unfold ratioX
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have hpQ : (p : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  field_simp [hpQ]

lemma equation_iff_ratioL_eq_one_add_ratioX {m : ℕ} (hm0 : m ≠ 0) :
    sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2) ↔
      ratioL m = 1 + ratioX m := by
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hmQ : ((m ^ 2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hm2
  have hsig := sigma_ratio_eq_ratioL hm0
  have hphi := phi_ratio_eq_ratioX hm0
  constructor
  · intro h
    have hq : (sigma 1 (m ^ 2) : ℚ) =
        ((m ^ 2 : ℕ) : ℚ) + (Nat.totient (m ^ 2) : ℚ) := by exact_mod_cast h
    calc
      ratioL m = (sigma 1 (m ^ 2) : ℚ) / ((m ^ 2 : ℕ) : ℚ) := hsig.symm
      _ = (((m ^ 2 : ℕ) : ℚ) + (Nat.totient (m ^ 2) : ℚ)) /
            ((m ^ 2 : ℕ) : ℚ) := by rw [hq]
      _ = 1 + (Nat.totient (m ^ 2) : ℚ) / ((m ^ 2 : ℕ) : ℚ) := by
            field_simp [hmQ]
      _ = 1 + ratioX m := by rw [hphi]
  · intro hL
    have hq : (sigma 1 (m ^ 2) : ℚ) =
        ((m ^ 2 : ℕ) : ℚ) + (Nat.totient (m ^ 2) : ℚ) := by
      calc
        (sigma 1 (m ^ 2) : ℚ) =
            ((sigma 1 (m ^ 2) : ℚ) / ((m ^ 2 : ℕ) : ℚ)) * ((m ^ 2 : ℕ) : ℚ) := by
              field_simp [hmQ]
        _ = (1 + ratioX m) * ((m ^ 2 : ℕ) : ℚ) := by rw [hsig, hL]
        _ = (1 + (Nat.totient (m ^ 2) : ℚ) / ((m ^ 2 : ℕ) : ℚ)) *
              ((m ^ 2 : ℕ) : ℚ) := by rw [hphi]
        _ = ((m ^ 2 : ℕ) : ℚ) + (Nat.totient (m ^ 2) : ℚ) := by
              field_simp [hmQ]
    exact_mod_cast hq

lemma equation_iff_ratioT_eq {m : ℕ} (hm0 : m ≠ 0) :
    sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2) ↔
      ratioT m = ratioX m * (1 + ratioX m) := by
  rw [equation_iff_ratioL_eq_one_add_ratioX hm0]
  have hX : ratioX m ≠ 0 := by
    unfold ratioX
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact one_sub_inv_prime_ne_zero (Nat.prime_of_mem_primeFactors hp)
  constructor
  · intro h
    have h' : ratioT m = (1 + ratioX m) * ratioX m := by
      rw [ratioL_eq_T_div_X, div_eq_iff hX] at h
      exact h
    rw [h']
    ring
  · intro h
    rw [ratioL_eq_T_div_X, h]
    field_simp [hX]

/-- Adding more prime factors can only decrease the support ratio product:
the product over all support primes is bounded above by the product over any
chosen subset of support primes. -/
lemma ratioX_le_prod_subset {m : ℕ} {t : Finset ℕ}
    (hsub : t ⊆ m.primeFactors) :
    ratioX m ≤ ∏ p ∈ t, (1 - (p : ℚ)⁻¹) := by
  classical
  let S := m.primeFactors
  let f : ℕ → ℚ := fun p => 1 - (p : ℚ)⁻¹
  have hbounds : ∀ p ∈ S, 0 ≤ f p ∧ f p ≤ 1 := by
    intro p hp
    have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hpPrime.two_le
    have hinvpos : 0 < (p : ℚ)⁻¹ := inv_pos.mpr (by linarith)
    have hinvle : (p : ℚ)⁻¹ ≤ (2 : ℚ)⁻¹ :=
      inv_anti₀ (by norm_num) hp2
    norm_num at hinvle
    have hinvle1 : (p : ℚ)⁻¹ ≤ 1 := by linarith
    constructor <;> dsimp [f] <;> linarith
  have hunion : t ∪ (S \ t) = S := Finset.union_sdiff_of_subset hsub
  have hdisj : Disjoint t (S \ t) := Finset.disjoint_sdiff
  have hprod_le_one : (∏ p ∈ S \ t, f p) ≤ 1 := by
    have hle : (∏ p ∈ S \ t, f p) ≤ ∏ p ∈ S \ t, (1 : ℚ) := by
      refine Finset.prod_le_prod (fun p hp => (hbounds p ?_).1) ?_
      · exact (Finset.mem_sdiff.mp hp).1
      · intro p hp
        exact (hbounds p (Finset.mem_sdiff.mp hp).1).2
    simpa using hle
  have hprod_nonneg : 0 ≤ ∏ p ∈ t, f p := by
    refine Finset.prod_nonneg ?_
    intro p hp
    exact (hbounds p (hsub hp)).1
  have hsplit : (∏ p ∈ S, f p) =
      (∏ p ∈ t, f p) * (∏ p ∈ S \ t, f p) := by
    rw [← Finset.prod_union hdisj, hunion]
  unfold ratioX
  change (∏ p ∈ S, f p) ≤ ∏ p ∈ t, f p
  rw [hsplit]
  exact mul_le_of_le_one_right hprod_nonneg hprod_le_one

end A228947
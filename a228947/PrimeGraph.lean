import Mathlib

open ArithmeticFunction

namespace A228947

/-- For a solution `m`, draw an edge `s → t` when the source prime `s` supplies the
target prime `t`: `t ∣ σ(s^(2 v_s(m)))`. -/
def primeEdge (m s t : ℕ) : Prop :=
  t ∣ sigma 1 (s ^ (2 * m.factorization s))

lemma geom_self_mod {p n : ℕ} (hp : 1 < p) :
    (∑ i ∈ Finset.range (n + 1), p ^ i) % p = 1 := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt hp]
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have hz : p ^ (n + 1) % p = 0 := by
      simp [pow_succ]
    rw [hz, Nat.add_zero, Nat.mod_eq_of_lt hp]

lemma not_dvd_sigma_prime_pow_self {p a : ℕ} (hp : p.Prime) :
    ¬ p ∣ sigma 1 (p ^ (2 * a)) := by
  rw [sigma_one_apply_prime_pow hp]
  have hmod := geom_self_mod (p := p) (n := 2 * a) hp.two_le
  intro hdvd
  have hzero : (∑ i ∈ Finset.range (2 * a + 1), p ^ i) % p = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp hdvd
  omega

lemma totient_sq_graph (m : ℕ) : Nat.totient (m ^ 2) = m * Nat.totient m := by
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

lemma m_dvd_sigma_sq_of_solution {m : ℕ}
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    m ∣ sigma 1 (m ^ 2) := by
  rw [heq]
  apply dvd_add
  · exact ⟨m, by ring⟩
  · rw [totient_sq_graph]
    exact ⟨Nat.totient m, by ring⟩

/-- Every prime factor has an incoming edge from a different prime factor: if `t ∣ m`,
then `t` divides `σ(m²)`, hence divides one factor `σ(s^(2 v_s(m)))`. -/
lemma exists_in_ne_of_solution {m : ℕ} (hm : Odd m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    {t : ℕ} (ht : t ∈ m.primeFactors) :
    ∃ s ∈ m.primeFactors, s ≠ t ∧ primeEdge m s t := by
  classical
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact absurd hm (by decide)
  have hprimet : t.Prime := Nat.prime_of_mem_primeFactors ht
  have ht_dvd_sigma : t ∣ sigma 1 (m ^ 2) :=
    dvd_trans (Nat.dvd_of_mem_primeFactors ht) (m_dvd_sigma_sq_of_solution heq)
  have h2 : (2 : ℕ) ≠ 0 := by norm_num
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hex : ∀ q ∈ m.primeFactors, (m ^ 2).factorization q = 2 * m.factorization q := by
    intro q hq
    rw [Nat.factorization_pow]
    simp
  have hfac : sigma 1 (m ^ 2) =
      ∏ q ∈ m.primeFactors, sigma 1 (q ^ (2 * m.factorization q)) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hm2,
      Nat.prod_factorization_eq_prod_primeFactors, Nat.primeFactors_pow m h2]
    refine Finset.prod_congr rfl (fun q hq => congr_arg (sigma 1) ?_)
    rw [hex q hq]
  rw [hfac] at ht_dvd_sigma
  have hdvd_prod := (Nat.prime_iff.mp hprimet).dvd_finsetProd_iff
    (S := m.primeFactors)
    (g := fun q => sigma 1 (q ^ (2 * m.factorization q)))
  rw [hdvd_prod] at ht_dvd_sigma
  obtain ⟨s, hs, hst⟩ := ht_dvd_sigma
  have hs_ne_t : s ≠ t := by
    intro hst_eq
    subst s
    exact not_dvd_sigma_prime_pow_self hprimet hst
  exact ⟨s, hs, hs_ne_t, hst⟩

/-- A finite nonempty set where every point has a distinct outgoing neighbor contains a
directed closed walk of length at least two. -/
lemma exists_closed_walk_of_finset {S : Finset ℕ} (hne : S.Nonempty)
    (R : ℕ → ℕ → Prop)
    (hR : ∀ p ∈ S, ∃ q ∈ S, q ≠ p ∧ R p q) :
    ∃ (g : {p // p ∈ S} → {p // p ∈ S}) (x : {p // p ∈ S}) (k : ℕ),
      2 ≤ k ∧ (∀ y, (g y).1 ≠ y.1) ∧
      (∀ y, R y.1 (g y).1) ∧ g^[k] x = x := by
  classical
  have hout : ∀ y : {p // p ∈ S}, ∃ z : {p // p ∈ S}, z.1 ≠ y.1 ∧ R y.1 z.1 := by
    intro y
    obtain ⟨z, hzS, hzne, hzR⟩ := hR y.1 y.2
    exact ⟨⟨z, hzS⟩, hzne, hzR⟩
  let g : {p // p ∈ S} → {p // p ∈ S} := fun y => Classical.choose (hout y)
  have hgne : ∀ y : {p // p ∈ S}, (g y).1 ≠ y.1 := by
    intro y
    exact (Classical.choose_spec (hout y)).1
  have hgR : ∀ y : {p // p ∈ S}, R y.1 (g y).1 := by
    intro y
    exact (Classical.choose_spec (hout y)).2
  obtain ⟨x0, hx0S⟩ := hne
  let x0' : {p // p ∈ S} := ⟨x0, hx0S⟩
  have hcard : Fintype.card {p // p ∈ S} = S.card := Fintype.card_coe S
  have hlt : Fintype.card {p // p ∈ S} < Fintype.card (Fin (S.card + 1)) := by
    rw [hcard, Fintype.card_fin]
    omega
  obtain ⟨i, j, hij, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (S.card + 1) => g^[t.1] x0') hlt
  have hij_val : i.1 ≠ j.1 := by
    intro h
    apply hij
    ext
    exact h
  have key : ∀ (a b : Fin (S.card + 1)), a.1 < b.1 →
      g^[a.1] x0' = g^[b.1] x0' →
      ∃ (g : {p // p ∈ S} → {p // p ∈ S}) (x : {p // p ∈ S}) (k : ℕ),
        2 ≤ k ∧ (∀ y, (g y).1 ≠ y.1) ∧
        (∀ y, R y.1 (g y).1) ∧ g^[k] x = x := by
    intro a b hab hEqab
    let k := b.1 - a.1
    let x := g^[a.1] x0'
    have hkpos : 0 < k := by omega
    have hk2 : 2 ≤ k := by
      by_contra hklt
      have hk1 : k = 1 := by omega
      have hxEq : g x = x := by
        have hb_eq : b.1 = a.1 + k := by omega
        have hstep : g^[b.1] x0' = g^[k] x := by
          rw [hb_eq, Nat.add_comm, Function.iterate_add_apply]
        rw [hstep] at hEqab
        have h' : g^[k] x = x := hEqab.symm
        rw [hk1] at h'
        simpa using h'
      have hne_sub : (g x).1 ≠ x.1 := hgne x
      exact hne_sub (by rw [hxEq])
    have hx_fixed : g^[k] x = x := by
      have hb_eq : b.1 = a.1 + k := by omega
      have hstep : g^[b.1] x0' = g^[k] x := by
        rw [hb_eq, Nat.add_comm, Function.iterate_add_apply]
      rw [hstep] at hEqab
      exact hEqab.symm
    exact ⟨g, x, k, hk2, hgne, hgR, hx_fixed⟩
  rcases lt_or_gt_of_ne hij_val with hltij | hgtij
  · exact key i j hltij hEq
  · exact key j i hgtij hEq.symm

/-- A finite nonempty set where every point has a distinct **incoming** neighbor produces a
forward directed closed walk of length at least two. -/
lemma exists_closed_walk_of_finset_of_predecessor {S : Finset ℕ} (hne : S.Nonempty)
    (R : ℕ → ℕ → Prop)
    (hR : ∀ p ∈ S, ∃ q ∈ S, q ≠ p ∧ R q p) :
    ∃ (f : ℕ → {p // p ∈ S}) (k : ℕ),
      2 ≤ k ∧
      (∀ i < k, R (f i).1 (f (i + 1)).1) ∧
      (∀ i < k, (f i).1 ≠ (f (i + 1)).1) ∧
      f k = f 0 := by
  obtain ⟨g, x, k, hk, hgne, hgR, hfix⟩ :=
    exists_closed_walk_of_finset hne (fun a b => R b a) (by
      intro p hp
      obtain ⟨q, hq, hqne, hRqp⟩ := hR p hp
      exact ⟨q, hq, hqne, hRqp⟩)
  let f : ℕ → {p // p ∈ S} := fun i => g^[k - i] x
  have hstep : ∀ i < k, f i = g (f (i + 1)) := by
    intro i hi
    have hsub : k - i = (k - (i + 1)) + 1 := by omega
    dsimp [f]
    rw [hsub, Function.iterate_succ_apply']
  refine ⟨f, k, hk, ?_, ?_, ?_⟩
  · intro i hi
    rw [hstep i hi]
    exact hgR (f (i + 1))
  · intro i hi heq
    have heq' : f i = f (i + 1) := Subtype.ext heq
    have hfix_step : g (f (i + 1)) = f (i + 1) := by
      rw [← hstep i hi, heq']
    exact hgne (f (i + 1)) (congrArg Subtype.val hfix_step)
  · dsimp [f]
    rw [Nat.sub_self, Function.iterate_zero_apply, hfix]

/-- Every solution with at least one prime factor produces a directed closed walk of prime
factors of length at least two, with arrows oriented from the supplying prime to the
prime receiving p-adic divisibility. -/
lemma prime_factor_closed_walk_of_solution {m : ℕ} (hm : Odd m)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (hne : m.primeFactors.Nonempty) :
    ∃ (f : ℕ → {p // p ∈ m.primeFactors}) (k : ℕ),
      2 ≤ k ∧
      (∀ i < k, primeEdge m (f i).1 (f (i + 1)).1) ∧
      f k = f 0 := by
  obtain ⟨f, k, hk, hedge, _, hfix⟩ :=
    exists_closed_walk_of_finset_of_predecessor hne (primeEdge m)
      (fun p hp => exists_in_ne_of_solution hm heq hp)
  exact ⟨f, k, hk, hedge, hfix⟩

end A228947
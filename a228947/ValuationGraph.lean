import PrimeGraph

open ArithmeticFunction

namespace A228947

/-- The p-adic weight of the edge `s → t`, i.e. the exact exponent of `t` supplied
by the source factor `σ(s^(2 v_s(m)))`. -/
def edgeVal (m s t : ℕ) : ℕ :=
  padicValNat t (sigma 1 (s ^ (2 * m.factorization s)))

/-- The demand at a vertex `p`: the exponent of `p` in `m`. -/
def vertexDemand (m p : ℕ) : ℕ :=
  m.factorization p

/-- Total p-adic supply arriving at `p` along all incoming edges `q → p`. -/
def weightedInSum (m p : ℕ) : ℕ :=
  ∑ q ∈ m.primeFactors, edgeVal m q p

lemma geom_mul_sub_one {q n : ℕ} (hq : 1 ≤ q) :
    (q - 1) * (∑ i ∈ Finset.range n, q ^ i) + 1 = q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ']
    have h1 : (q - 1) * q ^ n + q ^ n = q * q ^ n := by
      calc (q - 1) * q ^ n + q ^ n = (q - 1 + 1) * q ^ n := by ring
        _ = q * q ^ n := by rw [Nat.sub_add_cancel hq]
    omega

lemma sigma_sq_factorization_prod {m : ℕ} (hm0 : m ≠ 0) :
    sigma 1 (m ^ 2) =
      ∏ q ∈ m.primeFactors, sigma 1 (q ^ (2 * m.factorization q)) := by
  classical
  have h2 : (2 : ℕ) ≠ 0 := by norm_num
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm0
  have hex : ∀ q ∈ m.primeFactors, (m ^ 2).factorization q = 2 * m.factorization q := by
    intro q hq
    rw [Nat.factorization_pow]
    simp
  rw [isMultiplicative_sigma.multiplicative_factorization _ hm2,
    Nat.prod_factorization_eq_prod_primeFactors, Nat.primeFactors_pow m h2]
  refine Finset.prod_congr rfl (fun q hq => congr_arg (sigma 1) ?_)
  rw [hex q hq]

lemma factorization_sigma_sq_eq_sum_edgeVal {m p : ℕ} (hm0 : m ≠ 0)
    (hp : p.Prime) :
    (sigma 1 (m ^ 2)).factorization p =
      ∑ q ∈ m.primeFactors, edgeVal m q p := by
  classical
  have hprod := sigma_sq_factorization_prod hm0
  have hnonzero : ∀ q ∈ m.primeFactors,
      sigma 1 (q ^ (2 * m.factorization q)) ≠ 0 := by
    intro q hq
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
    exact (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hqprime.ne_zero)).ne'
  rw [hprod, Nat.factorization_prod_apply hnonzero]
  refine Finset.sum_congr rfl (fun q hq => ?_)
  rw [Nat.factorization_def _ hp]
  rfl

/-- Exact weighted flow balance: for a solution, the demand at every prime vertex is
bounded by the total p-adic weight arriving on its incoming edges. -/
theorem vertex_demand_le_supply_of_solution {m p : ℕ}
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (hp : p ∈ m.primeFactors) :
    m.factorization p ≤ weightedInSum m p := by
  have hm0 : m ≠ 0 := by
    intro h
    subst h
    simp at hp
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hsig0 : sigma 1 (m ^ 2) ≠ 0 := by
    exact (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero 2 hm0)).ne'
  have hdvd : m ∣ sigma 1 (m ^ 2) := m_dvd_sigma_sq_of_solution heq
  have hfac_le : m.factorization ≤ (sigma 1 (m ^ 2)).factorization :=
    (Nat.factorization_le_iff_dvd hm0 hsig0).mpr hdvd
  have hpoint := hfac_le p
  rw [factorization_sigma_sq_eq_sum_edgeVal hm0 hpprime] at hpoint
  simpa [weightedInSum] using hpoint

/-- The self-edge has zero weight: a prime never divides `σ(p^(2a))`. -/
lemma edgeVal_self_eq_zero {m p : ℕ} (hp : p.Prime) :
    edgeVal m p p = 0 := by
  exact padicValNat.eq_zero_of_not_dvd
    (not_dvd_sigma_prime_pow_self (p := p) (a := m.factorization p) hp)

/-- In a solution, the self-edge can be dropped from the incoming vertex supply inequality. -/
theorem vertex_demand_le_supply_erase_of_solution {m p : ℕ}
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2))
    (hp : p ∈ m.primeFactors) :
    m.factorization p ≤ ∑ q ∈ m.primeFactors.erase p, edgeVal m q p := by
  have h1 := vertex_demand_le_supply_of_solution heq hp
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hsplit := Finset.add_sum_erase (s := m.primeFactors)
    (f := fun q => edgeVal m q p) hp
  rw [edgeVal_self_eq_zero (m := m) hpprime, zero_add] at hsplit
  rw [hsplit]
  simpa [weightedInSum] using h1

/-- A positive edge weight is equivalent to a graph edge `s → t`. -/
lemma primeEdge_iff_edgeVal_pos {m s t : ℕ} (ht : t.Prime) (hs : s ≠ 0) :
    primeEdge m s t ↔ 0 < edgeVal m s t := by
  unfold primeEdge edgeVal
  haveI : Fact t.Prime := ⟨ht⟩
  have hsig0 : sigma 1 (s ^ (2 * m.factorization s)) ≠ 0 := by
    exact (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hs)).ne'
  have hiff := padicValNat_dvd_iff_le (p := t) (a := sigma 1 (s ^ (2 * m.factorization s))) (n := 1) hsig0
  have hiff' : t ∣ sigma 1 (s ^ (2 * m.factorization s)) ↔
      0 < padicValNat t (sigma 1 (s ^ (2 * m.factorization s))) := by
    rw [pow_one] at hiff
    exact hiff.trans (by omega)
  simpa using hiff'

/-- Exact p-adic valuation formula in the residue-one case `p ∣ q - 1`. -/
lemma padicValNat_sigma_prime_pow_of_dvd_sub_one {p q a : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hp2 : p ≠ 2)
    (hdiv : p ∣ q - 1) :
    padicValNat p (sigma 1 (q ^ (2 * a))) = padicValNat p (2 * a + 1) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hq2 : 2 ≤ q := hq.two_le
  set n := 2 * a + 1 with hn_def
  have hn_pos : 0 < n := by omega
  have hq1 : 1 ≤ q := by omega
  have hgeom := geom_mul_sub_one (q := q) (n := n) hq1
  have hsub_eq : q ^ n - 1 = (q - 1) * (∑ i ∈ Finset.range n, q ^ i) := by omega
  have hqminus_ne : q - 1 ≠ 0 := by omega
  have hsum_ne : (∑ i ∈ Finset.range n, q ^ i) ≠ 0 := by
    have hpos : 0 < ∑ i ∈ Finset.range n, q ^ i := by
      have : 0 < sigma 1 (q ^ (2 * a)) := by
        exact ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero _ hq.ne_zero)
      simpa [sigma_one_apply_prime_pow hq, hn_def] using this
    exact hpos.ne'
  have hval_prod : padicValNat p ((q - 1) * ∑ i ∈ Finset.range n, q ^ i) =
      padicValNat p (q - 1) + padicValNat p (∑ i ∈ Finset.range n, q ^ i) := by
    exact padicValNat.mul hqminus_ne hsum_ne
  have hnot_dvd_q : ¬ p ∣ q := by
    intro hpq
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq)
  -- Use the LTE lemma on q^n - 1.
  have hlte : padicValNat p (q ^ n - 1) =
      padicValNat p (q - 1) + padicValNat p n := by
    simpa using (padicValNat.pow_sub_pow (p := p) hpodd (by omega : 1 < q)
      (by simpa using hdiv) hnot_dvd_q hn_pos.ne')
  have hval_eq : padicValNat p (q ^ n - 1) =
      padicValNat p ((q - 1) * ∑ i ∈ Finset.range n, q ^ i) := by
    rw [hsub_eq]
  have hcancel : padicValNat p (∑ i ∈ Finset.range n, q ^ i) = padicValNat p n := by
    omega
  rw [sigma_one_apply_prime_pow hq]
  simpa [hn_def] using hcancel

/-- Exact p-adic valuation formula in the odd-order case: if `d > 0` divides `2a + 1`,
`p ∣ q^d - 1`, and `p ∤ q - 1`, then the geometric sum has the LTE valuation forced
by the `d`-th power relation. -/
lemma padicValNat_sigma_prime_pow_of_dvd_pow_sub_one {p q a d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hp2 : p ≠ 2)
    (hdpos : 0 < d) (hdvd : d ∣ 2 * a + 1)
    (hpd : p ∣ q ^ d - 1) (hnotdiv : ¬ p ∣ q - 1) :
    padicValNat p (sigma 1 (q ^ (2 * a))) =
      padicValNat p (q ^ d - 1) + padicValNat p ((2 * a + 1) / d) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hq2 : 2 ≤ q := hq.two_le
  set n := 2 * a + 1 with hn_def
  have hn_pos : 0 < n := by omega
  set m := n / d with hm_def
  have hnm : d * m = n := by
    rw [hm_def, mul_comm]
    exact Nat.div_mul_cancel hdvd
  have hm_pos : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro hm0
    have hn0 : n = 0 := by
      rw [← hnm, hm0, mul_zero]
    omega
  have hq1 : 1 ≤ q := by omega
  have hgeom := geom_mul_sub_one (q := q) (n := n) hq1
  have hsub_eq : q ^ n - 1 = (q - 1) * (∑ i ∈ Finset.range n, q ^ i) := by omega
  have hqminus_ne : q - 1 ≠ 0 := by omega
  have hsum_ne : (∑ i ∈ Finset.range n, q ^ i) ≠ 0 := by
    apply (Finset.sum_pos (s := Finset.range n)
      (f := fun i => q ^ i) (fun i hi => pow_pos (by omega : 0 < q) i)
      ⟨0, Finset.mem_range.mpr hn_pos⟩).ne'
  have hval_prod : padicValNat p ((q - 1) * ∑ i ∈ Finset.range n, q ^ i) =
      padicValNat p (q - 1) + padicValNat p (∑ i ∈ Finset.range n, q ^ i) := by
    exact padicValNat.mul hqminus_ne hsum_ne
  have hval_qminus_zero : padicValNat p (q - 1) = 0 :=
    padicValNat.eq_zero_of_not_dvd hnotdiv
  have hnot_dvd_q : ¬ p ∣ q := by
    intro hpq
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq)
  have hnot_dvd_qd : ¬ p ∣ q ^ d := by
    intro hpqd
    exact hnot_dvd_q (hp.dvd_of_dvd_pow hpqd)
  have hqd_gt : 1 < q ^ d := by
    exact one_lt_pow' (by omega : 1 < q) hdpos.ne'
  have hpow_eq : (q ^ d) ^ m = q ^ n := by
    rw [← pow_mul, hnm]
  have hlte : padicValNat p ((q ^ d) ^ m - 1) =
      padicValNat p (q ^ d - 1) + padicValNat p m := by
    simpa using (padicValNat.pow_sub_pow (p := p) hpodd hqd_gt hpd hnot_dvd_qd hm_pos.ne')
  have hval_sub : padicValNat p (q ^ n - 1) =
      padicValNat p (q ^ d - 1) + padicValNat p m := by
    rw [← hpow_eq]
    exact hlte
  have hval_sum : padicValNat p (∑ i ∈ Finset.range n, q ^ i) =
      padicValNat p (q ^ n - 1) := by
    have h1 : padicValNat p (q ^ n - 1) =
        padicValNat p (q - 1) + padicValNat p (∑ i ∈ Finset.range n, q ^ i) := by
      rw [hsub_eq]
      exact hval_prod
    rw [h1, hval_qminus_zero, zero_add]
  rw [sigma_one_apply_prime_pow hq]
  rw [← hn_def, hval_sum, hval_sub]

/-- Specialization of the LTE formula to the weight of edge `q → p` in the
residue-one case. -/
lemma edgeVal_eq_of_dvd_sub_one {m p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hp2 : p ≠ 2)
    (hdiv : p ∣ q - 1) :
    edgeVal m q p = padicValNat p (2 * m.factorization q + 1) := by
  unfold edgeVal
  exact padicValNat_sigma_prime_pow_of_dvd_sub_one hp hq hne hp2 hdiv

/-- Specialization of the LTE formula to the weight of edge `q → p` in the odd-order case. -/
lemma edgeVal_eq_of_dvd_pow_sub_one {m p q d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hp2 : p ≠ 2)
    (hdpos : 0 < d) (hdvd : d ∣ 2 * m.factorization q + 1)
    (hpd : p ∣ q ^ d - 1) (hnotdiv : ¬ p ∣ q - 1) :
    edgeVal m q p =
      padicValNat p (q ^ d - 1) +
        padicValNat p ((2 * m.factorization q + 1) / d) := by
  unfold edgeVal
  exact padicValNat_sigma_prime_pow_of_dvd_pow_sub_one hp hq hne hp2
    hdpos hdvd hpd hnotdiv

/-- Multiplicative order of `q` modulo `p`, represented in `ZMod p`. -/
noncomputable def primeOrder (p q : ℕ) : ℕ :=
  orderOf (q : ZMod p)

lemma zmod_natCast_ne_zero_of_not_dvd {p q : ℕ} (h : ¬ p ∣ q) :
    (q : ZMod p) ≠ 0 := by
  intro h0
  exact h ((ZMod.natCast_eq_zero_iff q p).mp h0)

lemma zmod_natCast_eq_one_iff_dvd_sub_one {p q : ℕ} (hq : 1 ≤ q) :
    (q : ZMod p) = 1 ↔ p ∣ q - 1 := by
  have hcast : (q : ZMod p) = ((1 : ℕ) : ZMod p) ↔ q ≡ 1 [MOD p] :=
    ZMod.natCast_eq_natCast_iff q 1 p
  constructor
  · intro h
    have hmod : q ≡ 1 [MOD p] := hcast.mp (by simpa using h)
    exact (Nat.modEq_iff_dvd' hq).mp hmod.symm
  · intro hd
    have hmod : 1 ≡ q [MOD p] := (Nat.modEq_iff_dvd' hq).mpr hd
    have hz : (q : ZMod p) = ((1 : ℕ) : ZMod p) := hcast.mpr hmod.symm
    simpa using hz

/-- In the residue-one case, the edge criterion is exhausted by `p ∣ 2a + 1`. -/
lemma dvd_sigma_prime_pow_iff_dvd_two_mul_add_one_of_dvd_sub_one
    {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (hdiv : p ∣ q - 1) :
    p ∣ sigma 1 (q ^ (2 * a)) ↔ p ∣ 2 * a + 1 := by
  have hq1 : 1 ≤ q := by have := hq.two_le; omega
  have hqmod : (q : ZMod p) = 1 :=
    (zmod_natCast_eq_one_iff_dvd_sub_one hq1).mpr hdiv
  rw [sigma_one_apply_prime_pow hq]
  have hsumcast :
      ((∑ i ∈ Finset.range (2 * a + 1), q ^ i : ℕ) : ZMod p) = (2 * a + 1 : ℕ) := by
    rw [Nat.cast_sum]
    simp [hqmod]
  constructor
  · intro hd
    have hzsum : ((∑ i ∈ Finset.range (2 * a + 1), q ^ i : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr hd
    have hzn : ((2 * a + 1 : ℕ) : ZMod p) = 0 := by
      rw [← hsumcast]
      exact hzsum
    exact (ZMod.natCast_eq_zero_iff (2 * a + 1) p).mp hzn
  · intro hd
    have hzn : ((2 * a + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff (2 * a + 1) p).mpr hd
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    rw [hsumcast]
    exact hzn

/-- In the odd-order case `p ∤ q - 1`, divisibility by `p` is equivalent to
`(q : ZMod p)^(2a+1) = 1`. -/
lemma dvd_sigma_prime_pow_iff_zmod_pow_eq_one_of_not_dvd_sub_one
    {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (hnot : ¬ p ∣ q - 1) :
    p ∣ sigma 1 (q ^ (2 * a)) ↔ (q : ZMod p) ^ (2 * a + 1) = 1 := by
  have hq1 : 1 ≤ q := by have := hq.two_le; omega
  have hgeom := geom_mul_sub_one (q := q) (n := 2 * a + 1) hq1
  have hsub : q ^ (2 * a + 1) - 1 = (q - 1) * sigma 1 (q ^ (2 * a)) := by
    rw [sigma_one_apply_prime_pow hq]
    omega
  have hqpow1 : 1 ≤ q ^ (2 * a + 1) := Nat.one_le_pow _ _ hq1
  constructor
  · intro hd
    have hdvd_sub : p ∣ q ^ (2 * a + 1) - 1 := by
      rw [hsub]
      exact dvd_mul_of_dvd_right hd (q - 1)
    have hz := (zmod_natCast_eq_one_iff_dvd_sub_one
      (p := p) (q := q ^ (2 * a + 1)) hqpow1).mpr hdvd_sub
    simpa [Nat.cast_pow] using hz
  · intro hz
    have hz' : ((q ^ (2 * a + 1) : ℕ) : ZMod p) = 1 := by
      simpa [Nat.cast_pow] using hz
    have hdvd_sub : p ∣ q ^ (2 * a + 1) - 1 :=
      (zmod_natCast_eq_one_iff_dvd_sub_one (p := p) (q := q ^ (2 * a + 1)) hqpow1).mp hz'
    have hdvd_mul : p ∣ (q - 1) * sigma 1 (q ^ (2 * a)) := by
      rwa [← hsub]
    rcases (Nat.prime_iff.mp hp).dvd_mul.mp hdvd_mul with h | h
    · exact absurd h hnot
    · exact h

/-- Multiplicative-order criterion for edge `q → p` in the odd-order case. -/
lemma primeEdge_iff_order_dvd_of_not_dvd_sub_one
    {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hnot : ¬ p ∣ q - 1) :
    primeEdge m q p ↔ primeOrder p q ∣ 2 * m.factorization q + 1 := by
  unfold primeEdge primeOrder
  rw [dvd_sigma_prime_pow_iff_zmod_pow_eq_one_of_not_dvd_sub_one
    (p := p) (q := q) (a := m.factorization q) hp hq hnot]
  exact (orderOf_dvd_iff_pow_eq_one (x := (q : ZMod p))
    (n := 2 * m.factorization q + 1)).symm

/-- The unified multiplicative-order edge criterion for an edge `q → p`. -/
theorem primeEdge_iff_order_dvd_or_dvd_sub_one
    {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    primeEdge m q p ↔
      (p ∣ q - 1 ∧ p ∣ 2 * m.factorization q + 1) ∨
      (¬ p ∣ q - 1 ∧ primeOrder p q ∣ 2 * m.factorization q + 1) := by
  by_cases h : p ∣ q - 1
  · have hcrit := dvd_sigma_prime_pow_iff_dvd_two_mul_add_one_of_dvd_sub_one
      (p := p) (q := q) (a := m.factorization q) hp hq h
    constructor
    · intro he
      exact Or.inl ⟨h, hcrit.mp he⟩
    · rintro (⟨_, hn⟩ | ⟨hnot, _⟩)
      · exact hcrit.mpr hn
      · exact absurd h hnot
  · have hcrit := primeEdge_iff_order_dvd_of_not_dvd_sub_one
      (m := m) (p := p) (q := q) hp hq hne h
    constructor
    · intro he
      exact Or.inr ⟨h, hcrit.mp he⟩
    · rintro (⟨hdiv, _⟩ | ⟨_, ho⟩)
      · exact absurd hdiv h
      · exact hcrit.mpr ho

/-- All arithmetic constraints carried by an edge `q → p` in the odd-order case:
the order is an odd integer `≥ 3` dividing both `p - 1` and `2a + 1`, and
`p ∣ q^d - 1`. -/
theorem primeEdge_order_constraints_of_not_dvd_sub_one
    {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hnot : ¬ p ∣ q - 1) (he : primeEdge m q p) :
    let d := primeOrder p q
    0 < d ∧ 3 ≤ d ∧ Odd d ∧ d ∣ p - 1 ∧
      d ∣ 2 * m.factorization q + 1 ∧ p ∣ q ^ d - 1 := by
  intro d
  haveI : Fact p.Prime := ⟨hp⟩
  have hdvd_n : d ∣ 2 * m.factorization q + 1 :=
    (primeEdge_iff_order_dvd_of_not_dvd_sub_one hp hq hne hnot).mp he
  have hnot_pq : ¬ p ∣ q := by
    intro hpq
    exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq)
  have hqmod : (q : ZMod p) ≠ 0 := zmod_natCast_ne_zero_of_not_dvd hnot_pq
  have hdvd_pm1 : d ∣ p - 1 := by
    simpa [d, primeOrder] using ZMod.orderOf_dvd_card_sub_one (p := p) (a := q) hqmod
  have hdpos : 0 < d := by
    by_contra hd0
    have hdz : d = 0 := by omega
    rw [hdz] at hdvd_pm1
    have hpm1zero : p - 1 = 0 := Nat.eq_zero_of_zero_dvd hdvd_pm1
    have := hp.two_le
    omega
  have hdne1 : d ≠ 1 := by
    intro hd1
    have hd1' : primeOrder p q = 1 := by simpa [d] using hd1
    have hqeq1 : (q : ZMod p) = 1 := by
      unfold primeOrder at hd1'
      exact orderOf_eq_one_iff.mp hd1'
    have hq1 : 1 ≤ q := by have := hq.two_le; omega
    exact hnot ((zmod_natCast_eq_one_iff_dvd_sub_one hq1).mp hqeq1)
  have hdodd : Odd d := by
    exact Odd.of_dvd_nat (n := 2 * m.factorization q + 1) (m := d)
      ⟨m.factorization q, rfl⟩ hdvd_n
  have hdge3 : 3 ≤ d := by
    rcases hdodd with ⟨k, hk⟩
    omega
  have hpd : p ∣ q ^ d - 1 := by
    have hpow : (q : ZMod p) ^ d = 1 := by
      simpa [primeOrder, d] using (pow_orderOf_eq_one (q : ZMod p))
    have hcast : ((q ^ d : ℕ) : ZMod p) = 1 := by
      simpa [Nat.cast_pow] using hpow
    have hq1 : 1 ≤ q := by have := hq.two_le; omega
    have hqpow1 : 1 ≤ q ^ d := Nat.one_le_pow _ _ hq1
    exact (zmod_natCast_eq_one_iff_dvd_sub_one (p := p) (q := q ^ d) hqpow1).mp hcast
  exact ⟨hdpos, hdge3, hdodd, hdvd_pm1, hdvd_n, hpd⟩

/-- Exact edge weight for edge `q → p` in the odd-order case, written using the
multiplicative order. -/
theorem edgeVal_eq_order_weight_of_not_dvd_sub_one
    {m p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hne : p ≠ q)
    (hnot : ¬ p ∣ q - 1) (he : primeEdge m q p) :
    edgeVal m q p =
      padicValNat p (q ^ primeOrder p q - 1) +
        padicValNat p ((2 * m.factorization q + 1) / primeOrder p q) := by
  have hcon := primeEdge_order_constraints_of_not_dvd_sub_one hp hq hne hnot he
  rcases hcon with ⟨hdpos, -, -, -, hdvd, hpd⟩
  exact edgeVal_eq_of_dvd_pow_sub_one hp hq hne hp2 hdpos hdvd hpd hnot

end A228947